module
public import WeakUnits.NaturalIdentityLaws

@[expose] public section

/-! # Detection by one endomorphism action when the object admits a unit -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Realization (realize send)
open Labels.Arrays (pairAt table Closed strict_value)
open Disks (globes)
open RealizedProduct (Same)
variable (r : U.Recursive) {P : Space (site n)} {M : Marking (globes n) P}

variable {z : U.layer.X (bd x x)} (k : WeakUnit D z) (u : U.layer.X (bd x x))
include r k

theorem by_left :
    WeakUnit D u ↔ Same (left D u x) (Transform.id _) := by
  refine ⟨fun t => left_identity D r u t x,fun t => ?_⟩
  apply (left_cancel r D k u).mpr
  have v := pointwise (Classical.choice (inverse_of_identity t)) (theta n).pt
  exact ⟨(idempotence_iff D r u).mp ((Rect.Direct.component
    (p := left D u x) (q := Transform.id _) t (theta n).pt).vertices (vertex U u)),
    injective_of_equiv (HEquiv.transport (compares_left D u x (theta n).pt) v)⟩

theorem by_right :
    WeakUnit D u ↔ Same (right D u x) (Transform.id _) := by
  refine ⟨fun t => right_identity D r u t x,fun t => ?_⟩
  apply (right_cancel r D k u).mpr
  have v := pointwise (Classical.choice (inverse_of_identity t)) (theta n).pt
  have c := ((compares_right D u x (theta n).pt).vertices (vertex U u)).trans
    (rho_class r D u u)
  have b := (Rect.Direct.component (p := right D u x) (q := Transform.id _) t
    (theta n).pt).vertices (vertex U u)
  exact ⟨(classes r _ _ _).mp (c.symm.trans b),
    injective_of_equiv (HEquiv.transport (compares_right D u x (theta n).pt) v)⟩

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
