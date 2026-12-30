module
public import Geometry.CylinderBoundaryMaps
public import WeakUnits.AssembledCompletionTest

@[expose] public section

/-! # The actual cylinder completion and its prescribed enriched objects -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Enrichment.Reconstruction (built onFunctor Comparison)
open GlobularCylinder (weakUnits marked)
noncomputable section
variable {n : ℕ} {A B : Enrichment.Category n}
abbrev target (C : Enrichment.Category n) := completed (weakUnits (built C))

def evaluation (C : Enrichment.Category n) : Comparison C (read (target C)) where
  map := readMap (iso (weakUnits (built C))).inv
  target := CellLabels.segal (built C).val .unit
  equiv := point_iso (iso (weakUnits (built C))).symm

abbrev name (C : Enrichment.Category n) (x : C.O) :=
  Labels.point (A := Enrichment.front C.O n) (a := PUnit.unit)
    (N := (Enrichment.baseModel C.op).system) (h := Nat.zero_lt_succ n)
    (label (weakUnits (built C))) x

theorem name_eq (C : Enrichment.Category n) (x : C.O) :
    (evaluation C).point x = name C x := rfl

theorem dense (C : Enrichment.Category n) :
    Outer.DK.Dense (C := theta n) (X := read (target C)) (name C) :=
  (evaluation C).covers

def realize (F : Enrichment.Functor A B) : target A ⟶ target B :=
  send (marked (onFunctor F))

theorem compatible (F : Enrichment.Functor A B) :
    (evaluation A).map.thenMap (readMap (realize F)) =
      (onFunctor F).send.thenMap (evaluation B).map := by
  have e : (iso (weakUnits (built A))).inv ≫ realize F =
      transform (Realization.send (marked (onFunctor F))) ≫ (iso (weakUnits (built B))).inv := by
    unfold realize
    rw [Iso.eq_comp_inv,Category.assoc,natural,Iso.inv_hom_id_assoc]
  exact congrArg readMap e

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
