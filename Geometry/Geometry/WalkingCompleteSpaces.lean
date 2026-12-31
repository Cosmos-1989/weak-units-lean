module
public import Geometry.CompleteByAxes
public import Geometry.CoreMappingTests

@[expose] public section

/-! # Standard core inclusions and the walking isomorphism characterize the complete targets -/
namespace WeakUnits.Geometry.Sites.RezkTests
open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.Outer Theta.Positive.Outer.Axes
open WeakUnits.Rezk.Kan WeakUnits.Rezk.Kan.Basis
open Theta.Positive.Boundary Support
noncomputable section
local instance : ModelCategory SSet.{0} := KanQuillen.model
variable {C : Theta.Cat} {n m : ℕ} {Z : Pasting.Simp}
variable {D : Theta.Cat} {F G X : Sites.Full D}

theorem restriction_fibration (a : F ⟶ G) (i : Mono a) (h : Sites.Fibrant X) :
    Fibration (Sites.pre a X) :=
  Small.fibration (Entire.kan ((mono_iff _).mp i) ((Sites.fibrant_iff _).mp h))

theorem restrict_iff (a : F ⟶ G) (i : Mono a) (h : Sites.Fibrant X) :
    Small.Trivial (Sites.pre a X) ↔ Small.weak (Sites.pre a X) :=
  (KanQuillen.acyclic_fibration_iff _).symm.trans
    ((show Fibration (Sites.pre a X) ∧ WeakEquivalence (Sites.pre a X) ↔
      WeakEquivalence (Sites.pre a X) from
      ⟨And.right, fun w => ⟨restriction_fibration a i h,w⟩⟩).trans (KanQuillen.weak _))

open SegalSpace

def Model (X : Sites.Full (theta n)) : Prop :=
  Sites.Fibrant X ∧
    (∀ x, Small.weak (Sites.pre (SegalSpace.core (thetaSystem n) x) X)) ∧ allLines Small.weak X

theorem model_iff (X : Sites.Full (theta n)) :
    Model X ↔ Sites.Complete X := by
  rw [complete_by_axes,Theta.Direct.segal_iff,← local_iff,SegalSpace.Local,and_assoc,Model]
  exact and_congr_right fun k =>
    and_congr (forall_congr' fun x => (restrict_iff _ (core_mono _ x) k).symm) Iff.rfl

end
end WeakUnits.Geometry.Sites.RezkTests
