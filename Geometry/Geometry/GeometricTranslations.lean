module
public import Geometry.GeometricPasting
public import Geometry.ComponentTests
public import WeakUnits.CancellationByUnits

@[expose] public section

/-! # One-sided detection on the path components of the endomorphism space -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Units
open Cells Cells.Native Cells.Native.Tower Cells.Native.Tower.Coord
open Cells.Native.Tower.Tensor
open ComponentsOfSpace (induced one_iff joined_iff)
open Theta Theta.Site
variable {B : Type} {d n w : ℕ} {S : Signature B d w} {A : Layer S} {a : B}
  {U : Tower w A.next n} {h : d < w} {x : A.X a} {D : Binary h U a}
  {p e : U.layer.X (bd x x)}

def location (p : U.layer.X (bd x x)) : space (spaceAt U x x) :=
  Geometry.vertex _ (Tensor.vertex U p)

def Idempotent (h : d < w) (p : U.layer.X (bd x x)) : Prop :=
  Joined (location (U := U) (x := x) (U.layer.op (high h x x x) p p)) (location (U := U) (x := x) p)

/-- The unit test after geometric realization. -/
structure Test (D : Binary h U a) (p : U.layer.X (bd x x)) : Prop where
  idem : Idempotent (U := U) (x := x) h p
  left : ∀ y t, RealizedEquivalence (lambda D p y t)
  right : ∀ y t, RealizedEquivalence (rho D p y t)

theorem idem_iff (r : U.Recursive) :
    Idempotent (U := U) (x := x) h p ↔ Tensor.Idempotent (U := U) h p :=
  joined_iff.trans (classes r _ _ _)

theorem components {X Y : Pasting.Simp} {f : Pasting.Map X Y} (e : RealizedEquivalence f) :
    Function.Bijective (induced f) := by
  obtain ⟨z,h⟩ := e
  unfold induced
  rw [← h]
  exact (Based.componentIso z).bijective

theorem geometric (r : U.Recursive) (k : WeakUnit D p) : Test D p :=
  ⟨(idem_iff r).mpr k.idem,fun y t => of_hequiv (k.left y t),
    fun y t => of_hequiv (k.right y t)⟩

variable (r : U.Recursive) (k : WeakUnit D e)
include r k

theorem left_detection (p : U.layer.X (bd x x)) :
    WeakUnit D p ↔ Idempotent (U := U) (x := x) h p ∧
      Function.Injective (induced (lambda D p x (theta n).pt)) :=
  (left_cancel r D k p).trans (and_congr (idem_iff r).symm (one_iff _).symm)

theorem right_detection (p : U.layer.X (bd x x)) :
    WeakUnit D p ↔ Idempotent (U := U) (x := x) h p ∧
      Function.Injective (induced (rho D p x (theta n).pt)) :=
  (right_cancel r D k p).trans (and_congr (idem_iff r).symm (one_iff _).symm)

theorem test_iff (p : U.layer.X (bd x x)) : Test D p ↔ WeakUnit D p :=
  ⟨fun v => (left_detection r k p).mpr ⟨v.idem,(components (v.left x _)).1⟩,geometric r⟩

end Units
end
end WeakUnits.Geometry
