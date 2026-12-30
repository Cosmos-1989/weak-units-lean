module
public import WeakUnits.EnrichedIdempotentImage

@[expose] public section

/-! # Identity classes test exactly the outer marking and suffice for reconstruction -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open RealizedProduct (Same Inverse together)
open Tower.Tensor
noncomputable section
variable {n : Nat} {X Y : Model n}
open Selection (on_point)
variable {A B C : Category n} {x y z : A.O}
open Actions (Class rep mult identity valueAt)
variable {M : Model n}
namespace Multiplicative
open Globular.Products (onArrows)
open Actions (multiply)
variable (F : Multiplicative A B)
theorem at_unit (p : Vertex (A.hom x x)) (e : Weak A.op p) :
    Weak B.op (app (F.arr x x) p) ↔ F.image x = identity B (F.obj x) := by
  rw [F.candidate p e]
  exact (Actions.is_identity (A := B) (x := F.obj x) _).symm

theorem criterion : F.Preserves ↔ ∀ x, F.image x = identity B (F.obj x) :=
  ⟨fun e x => (F.at_unit _ (A.units x).choose_spec).mp (e x _ (A.units x).choose_spec),
    fun e _ p w => (F.at_unit p w).mpr (e _)⟩

theorem one_per_object : F.Preserves ↔
    ∀ x, ∃ p : Vertex (A.hom x x), Weak A.op p ∧ Weak B.op (app (F.arr x x) p) := by
  refine ⟨fun e x => ⟨_,(A.units x).choose_spec,e x _ (A.units x).choose_spec⟩,fun e => ?_⟩
  apply F.criterion.mpr
  intro x
  obtain ⟨p,h,k⟩ := e x
  exact (F.at_unit p h).mp k

theorem hits_identity (x : A.O)
    (e : ∃ a : Class (A.hom x x), F.onArrows₀ a = identity B (F.obj x)) :
    F.image x = identity B (F.obj x) := by
  obtain ⟨a,h⟩ := e
  have t : Actions.mult B.op (F.image x) (F.onArrows₀ a) = F.onArrows₀ a :=
    (F.on_mult (identity A x) a).symm.trans
      (congrArg (F.onArrows₀ (x := x) (y := x)) (Actions.left_id A.op (A.units x).choose_spec a))
  rw [h] at t
  exact (Actions.right_id B.op (B.units (F.obj x)).choose_spec (F.image x)).symm.trans t

theorem local_iff : F.Preserves ↔
    ∀ x, ∃ a : Class (A.hom x x), F.onArrows₀ a = identity B (F.obj x) :=
  ⟨fun e x => ⟨identity A x,F.criterion.mp e x⟩,fun e => F.criterion.mpr fun x => F.hits_identity x (e x)⟩

theorem automatic (e : ∀ x, (F.arr x x).read.DK) : F.Preserves :=
  F.local_iff.mpr fun x =>
    (Globular.Ground.bijective (((F.arr x x).criterion.mpr (e x)) (theta n).pt)).2 _

end Multiplicative
end
end WeakUnits.Cells.Native.Enrichment
