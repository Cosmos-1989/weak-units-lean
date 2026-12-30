module
public import WeakUnits.IntermediateObservation

@[expose] public section

/-! # The strict pullback of actual choices and principal values -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}
open Diagram.Base (constants)
open Pasting.Fork (obj last pair alongLeft)
variable (S : Stage B) (d : Problem B T U)

abbrev matchingPairs := obj (observe S d) (constants S.punctured (S.target d))

noncomputable def changeChoices : SimpIso (matchingPairs S d)
    (obj (S.based d).readCone (constants S.punctured (S.target d))) where
  to := alongLeft (unpack S d) _ _
  inv := pair ((Pasting.Fork.first _ _).thenMap (pack S d)) (last _ _) (by
    intro n a
    exact (congrArg (S.based d).readCone.app (unpack_pack a.fst)).trans a.meet)
  left a := Pasting.Fork.Pair.ext (pack_unpack a.fst) rfl
  right a := Pasting.Fork.Pair.ext (unpack_pack a.fst) rfl

noncomputable def pullbackIso : SimpIso (S.resolved d) (matchingPairs S d) :=
  ((S.resolvedIso d).symm.seq (S.based d).functionPullback).seq (changeChoices S d).symm

def assembleSolution : Map d.solutions (matchingPairs S d) :=
  pair (fromSolution S d) (d.localize S.globe.label) constant_on_solution

theorem as_cone :
    (assembleSolution S d).thenMap (changeChoices S d).to =
      (S.compare d).thenMap (S.based d).functionPullback.to := by
  apply Map.ext
  intro n a
  exact Pasting.Fork.Pair.ext (congrArg (fun f => Map.app f a) (solution_cone S d)) rfl

theorem matches_equiv (h : InjectiveFibrant T) : HEquiv (assembleSolution S d) := by
  refine HEquiv.cancel_right (HEquiv.of_iso (changeChoices S d)) ?_
  rw [as_cone]
  exact (S.compare_equiv d h).comp (HEquiv.of_iso (S.based d).functionPullback)

end Stage.Intermediate

end WeakUnits.Theta.Attachment
