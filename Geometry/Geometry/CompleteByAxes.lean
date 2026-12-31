module
public import Geometry.WalkingRestriction

@[expose] public section

/-! # Weak equivalences on the walking isomorphisms of all fixed horizontal axes -/
namespace WeakUnits.Geometry.Sites.RezkTests
open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.Outer Theta.Positive.Outer.Axes
open WeakUnits.Rezk.Kan WeakUnits.Rezk.Kan.Basis
open Theta.Positive.Boundary Support
noncomputable section
local instance : ModelCategory SSet.{0} := KanQuillen.model
variable {C : Theta.Cat} {n m : ℕ} {Z : Pasting.Simp}
def FamilyTest (n : ℕ) := ∀ (T : Pre (theta n)) {Z : Pasting.Simp}
    (B : Boundary (Theta.Positive.restrict (site n) T) Z), OverBase B → Prop

def Tests (P : MorphismProperty SSet.{0}) : ∀ n, FamilyTest n :=
  Nat.rec (motive := FamilyTest) (fun _ {_} _ _ => True)
    (fun n ih T {_} B e =>
      (∀ z, P (axisMap (C := theta n) (atBoundary B e z))) ∧
        ih (under T) (suspended (W := site n) B) (over_suspension B))

def allLines (P : MorphismProperty SSet.{0}) (X : Sites.Full (theta n)) : Prop :=
  Tests P n (Sites.read X) (closed (site n) (Sites.read X)) (fun _ _ => rfl)

theorem all_iff {T : Pre (theta n)} {B : Boundary (restrict (site n) T) Z}
    (d : B.Good (thetaSystem n)) (l : B.LiftsOver) :
    EveryAxis n T B d.allMaps ↔ Tests Small.weak n T B d.allMaps := by
  induction n generalizing Z with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact and_congr (forall_congr' fun z =>
      (walking_iff_weak (fixed_segal d l z)).trans (KanQuillen.weak _))
      (ih d.next (l.next d))

theorem complete_by_axes (X : Sites.Full (theta n)) :
    Sites.Complete X ↔ Theta.Direct.Segal (Sites.read X) ∧ allLines Small.weak X := by
  rw [Sites.complete_iff,Axes.complete_iff]
  refine and_congr_right fun h => ?_
  have k := (Theta.Direct.segal_iff _).mp h
  exact all_iff (good k (site n)) (over_closed k.injective _)

end
end WeakUnits.Geometry.Sites.RezkTests
