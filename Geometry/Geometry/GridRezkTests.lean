module
public import WeakUnits.GridWalkingModels
public import Geometry.WalkingRestriction
public import Geometry.GridPresentations

@[expose] public section

/-! # Weak equivalences on the walking isomorphism in all iterated directions -/
namespace WeakUnits.Geometry.Sites.RezkTests
open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.Outer Theta.Positive.Outer.Axes
open WeakUnits.Rezk.Kan WeakUnits.Rezk.Kan.Basis
open Theta.Positive.Boundary Support
noncomputable section
local instance gridModel : ModelCategory SSet.{0} := KanQuillen.model
variable {C : Theta.Cat} {n m : ℕ} {Z : Pasting.Simp}
open Theta.Positive.Rect (product delta)
open Theta.Positive.Rect.Direct (Iterated Walk row Spines outerSpace TopDiscrete RezkGrid)
open Theta.Positive.Rect.Prolong.Full (Regular)
open Theta.Positive.Rect.Multi (Fold TopHoms)
open Pasting (Arrow WeakMap HEquiv)
abbrev gridAxis (Y : Pre (delta C)) := axisMap (C := theta 0) (outerSpace Y)

theorem grid_walk {Y : Pre (delta C)} (k : Regular Y) :
    Walk Y ↔ Small.weak (gridAxis Y) :=
  (Theta.Direct.walking_test (C := theta 0) (outerSpace Y)).trans
    ((walking_iff_weak (n := 0) (Rect.Direct.outer_segal k)).trans (KanQuillen.weak _))

def Grid : (n : ℕ) → Pre (product n) → Prop :=
  Nat.rec (motive := fun n => Pre (product n) → Prop)
    (fun U => InjectiveFor WeakMap U)
    (fun n test U => InjectiveFor WeakMap U ∧
      (∀ t, HEquiv (U.act (x := (0,t)) (y := (0,(product n).pt))
        (Arrow.ident 0,(product n).last t))) ∧
      Spines U ∧ Small.weak (gridAxis U) ∧ ∀ a, test (row (C := product n) U a))

theorem grid_iff (n : ℕ) (U : Pre (product n)) : Grid n U ↔ Iterated n U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Iterated,Grid]
    refine and_congr_right fun a => and_congr_right fun b => and_congr_right fun c => ?_
    have r : Regular U := ⟨(Pasting.injective_iff _).mp a,b,Rect.Direct.spines_iff.mp c⟩
    exact and_congr ((grid_walk r).symm.trans (Rect.Direct.walk_iff r))
      (forall_congr' fun i => ih _)

end
end WeakUnits.Geometry.Sites.RezkTests
