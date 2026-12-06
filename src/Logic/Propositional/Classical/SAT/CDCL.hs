{-# LANGUAGE GHC2021 #-}
{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MonoLocalBinds #-}
{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecordWildCards #-}
{-# OPTIONS_GHC -Wno-name-shadowing #-}

-- | Conflict-driven clause learning backed by fine-grained Pure Borrow stores.
module Logic.Propositional.Classical.SAT.CDCL (
  solve,
  solveVarId,
  CDCLOptions (..),
  defaultOptions,
  VariableSelection (..),
  defaultAdaptiveFactor,
  RestartStrategy (..),
  defaultRestartStrategy,
  defaultExponentialRestart,
  defaultLubyRestart,
  luby,
  SolverStats (..),
  solveWith,
  solveVarIdWith,
  solveVarIdWithStats,
  normalizedClausesForTest,

  -- * Re-exports
  CNF (..),
  CNFClause (..),
  Literal (..),
  VarId (..),
) where

import Control.Functor.Linear qualified as Control
import Control.Functor.Linear.State.Extra qualified as State
import Control.Monad.Borrow.Pure
import Data.Foldable qualified as Foldable
import Data.HashMap.RobinHood.Mutable.Linear.Borrow qualified as HashMap
import Data.HashSet qualified as HashSet
import Data.Hashable (Hashable)
import Data.Unrestricted.Linear (UrT (..), liftUrT, runUrT)
import Data.Unrestricted.Linear qualified as Ur
import Logic.Propositional.Classical.SAT.CDCL.Runtime.Internal (normalizedClausesForTest)
import Logic.Propositional.Classical.SAT.CDCL.Solver.Internal qualified as Solver
import Logic.Propositional.Classical.SAT.CDCL.Types
import Logic.Propositional.Classical.SAT.Types
import Logic.Propositional.Syntax.NormalForm.Classical.Conjunctive
import Prelude.Linear
import Prelude qualified as NonLinear

solve :: (Hashable variable) => CNF variable -> SatResult (Model variable)
{-# INLINE solve #-}
solve = solveWith defaultOptions

solveWith ::
  (Hashable variable) =>
  CDCLOptions ->
  CNF variable ->
  SatResult (Model variable)
{-# INLINE [1] solveWith #-}
{-# ANN solveWith "HLint: ignore Avoid lambda" #-}
solveWith options cnf =
  case solveSparseByPureLiterals cnf of
    Just model -> Satisfiable model
    Nothing ->
      unur $
        linearly \linear ->
          runBO linear Control.do
            (forward, forwardLender) <- borrowLinearlyM (HashMap.empty 128)
            (reverseMap, reverseLender) <- borrowLinearlyM (HashMap.empty 128)
            (Ur renamed, (forward, reverseMap, Ur _)) <-
              State.runStateT
                ( runUrT
                    ( NonLinear.traverse
                        (\variable -> liftUrT (renameCNF variable))
                        cnf
                    )
                )
                (forward, reverseMap, Ur 0)
            let !() = consume forward
            let !(Ur sharedReverse) = share reverseMap
            case NonLinear.fst
              ( Solver.solveVarIdWithStats
                  options
                  renamed
              ) of
              Unsat ->
                pureAfter
                  ( consume (reclaim forwardLender) `lseq`
                      consume (reclaim reverseLender) `lseq`
                        Ur Unsat
                  )
              Satisfiable model -> Control.do
                Ur unrenamed <- unrenameModel model sharedReverse
                pureAfter
                  ( consume (reclaim forwardLender) `lseq`
                      consume (reclaim reverseLender) `lseq`
                        Ur (Satisfiable unrenamed)
                  )

solveSparseByPureLiterals ::
  (Hashable variable) =>
  CNF variable ->
  Maybe (Model variable)
{-# INLINE solveSparseByPureLiterals #-}
solveSparseByPureLiterals (CNF clauses)
  | NonLinear.not (hasWideFirstClause clauses) = Nothing
  | NonLinear.not (hasAtMost 64 clauses) = Nothing
  | otherwise =
      let !clauseCount = NonLinear.length clauses
          !literalCount =
            Foldable.foldl'
              ( \count (CNFClause clause) ->
                  count + NonLinear.length clause
              )
              0
              clauses
       in if literalCount < 8 * clauseCount
            then Nothing
            else eliminate clauses NonLinear.mempty
  where
    hasAtMost :: Int -> [element] -> Bool
    hasAtMost _ [] = True
    hasAtMost 0 _ = False
    hasAtMost count (_ : rest) =
      hasAtMost (count - 1) rest

    hasWideFirstClause [] = True
    hasWideFirstClause (CNFClause clause : _) =
      hasAtLeast 8 clause

    hasAtLeast :: Int -> [element] -> Bool
    hasAtLeast 0 _ = True
    hasAtLeast _ [] = False
    hasAtLeast count (_ : rest) =
      hasAtLeast (count - 1) rest

    eliminate [] model = Just model
    eliminate active model =
      let (!positiveVariables, !negativeVariables) =
            Foldable.foldl'
              collectClause
              (HashSet.empty, HashSet.empty)
              active
          !purePositive =
            positiveVariables
              `HashSet.difference` negativeVariables
          !pureNegative =
            negativeVariables
              `HashSet.difference` positiveVariables
          !pureModel =
            Model
              { positive = purePositive
              , negative = pureNegative
              }
       in if HashSet.null purePositive
            NonLinear.&& HashSet.null pureNegative
            then Nothing
            else
              eliminate
                ( NonLinear.filter
                    ( NonLinear.not
                        NonLinear.. isCovered
                          purePositive
                          pureNegative
                    )
                    active
                )
                (model NonLinear.<> pureModel)

    collectClause
      (!positiveVariables, !negativeVariables)
      (CNFClause clause) =
        Foldable.foldl'
          collectLiteral
          (positiveVariables, negativeVariables)
          clause

    collectLiteral
      (!positiveVariables, !negativeVariables) = \case
        Positive variable ->
          ( HashSet.insert variable positiveVariables
          , negativeVariables
          )
        Negative variable ->
          ( positiveVariables
          , HashSet.insert variable negativeVariables
          )

    isCovered purePositive pureNegative (CNFClause clause) =
      NonLinear.any
        ( \case
            Positive variable ->
              HashSet.member variable purePositive
            Negative variable ->
              HashSet.member variable pureNegative
        )
        clause

unrenameModel ::
  (Hashable variable) =>
  Model VarId ->
  Share α (HashMap.HashMap VarId variable) ->
  BO α (Ur (Model variable))
unrenameModel (Model positiveIds negativeIds) reverseMap = Control.do
  Ur !positive <- unrenameSet positiveIds reverseMap
  Ur !negative <- unrenameSet negativeIds reverseMap
  Control.pure (Ur Model {..})

unrenameSet ::
  (Hashable variable) =>
  HashSet.HashSet VarId ->
  Share α (HashMap.HashMap VarId variable) ->
  BO α (Ur (HashSet.HashSet variable))
{-# INLINE unrenameSet #-}
unrenameSet variables reverseMap =
  Control.fmap (Ur.lift HashSet.fromList) $
    runUrT $
      NonLinear.traverse
        ( \variable ->
            UrT $ Control.do
              (Ur found, shared) <- HashMap.lookup variable reverseMap
              let !() = consume shared
              Control.pure $
                Ur $
                  fromMaybe
                    ( error
                        ( "unrenameModel: variable out of bound: "
                            <> show variable
                        )
                    )
                    found
        )
        (HashSet.toList variables)

renameCNF ::
  (Hashable variable) =>
  variable ->
  State.StateT
    ( Mut α (HashMap.HashMap variable VarId)
    , Mut α (HashMap.HashMap VarId variable)
    , Ur VarId
    )
    (BO α)
    VarId
renameCNF variable = State.StateT \(forward, reverseMap, Ur nextId) -> Control.do
  (Ur existing, forward) <- HashMap.lookup variable forward
  case existing of
    Just identifier ->
      Control.pure (identifier, (forward, reverseMap, Ur nextId))
    Nothing -> Control.do
      (Ur _, forward) <- HashMap.insert variable nextId forward
      (Ur _, reverseMap) <- HashMap.insert nextId variable reverseMap
      Control.pure (nextId, (forward, reverseMap, Ur (nextId NonLinear.+ 1)))

{-# RULES "solveWith/VarId" solveWith = solveVarIdWith #-}

solveVarId :: CNF VarId -> SatResult (Model VarId)
{-# INLINE solveVarId #-}
solveVarId = solveVarIdWith defaultOptions

solveVarIdWith ::
  CDCLOptions ->
  CNF VarId ->
  SatResult (Model VarId)
{-# INLINE solveVarIdWith #-}
solveVarIdWith options cnf =
  case solveSparseByPureLiterals cnf of
    Just model -> Satisfiable model
    Nothing ->
      NonLinear.fst
        (Solver.solveVarIdWithStats options cnf)

solveVarIdWithStats ::
  CDCLOptions ->
  CNF VarId ->
  (SatResult (Model VarId), SolverStats)
solveVarIdWithStats options cnf =
  case solveSparseByPureLiterals cnf of
    Just model ->
      (Satisfiable model, zeroSolverStats)
    Nothing ->
      Solver.solveVarIdWithStats options cnf
