module
public import Geometry.CylinderDescent
public import Geometry.CoproductSections

@[expose] public section

/-! # Both ends are disjoint, even when the selected vertices coincide -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

abbrev ends := simplicial (upper A) ⨿ simplicial (upper A)
abbrev target := simplicial X ⨿ simplicial (lower A)

def insert : ends A ⟶ simplicial (tube A) :=
  coprod.desc (transform (endMap A 0)) (transform (endMap A 1))

def evaluate : ends A ⟶ target A :=
  coprod.desc (transform (selected A) ≫ coprod.inl) (transform (collapse A) ≫ coprod.inr)

def legs : target A ⟶ simplicial A.attach :=
  coprod.desc (transform A.inclusion) (transform (bottom A))

theorem end_mono (i : Fin 2) : CategoryTheory.Mono (transform (endMap A i)) :=
  (mono_iff _).mpr fun _ _ _ _ e => congrArg Prod.fst e

theorem insert_mono : CategoryTheory.Mono (insert A) := by
  apply coprod_mono _ _ (end_mono A 0) (end_mono A 1)
  intro x m u v h
  exact Fin.zero_ne_one ((endpoints A (x := x.unop) (n := m.unop.len) u v 0 1 h).1)

theorem comm : insert A ≫ transform (segment A) = evaluate A ≫ legs A := by
  apply coprod.hom_ext
  · unfold insert evaluate legs
    rw [coprod.inl_desc_assoc,coprod.inl_desc_assoc,Category.assoc,coprod.inl_desc]
    exact read_injective (start A)
  unfold insert evaluate legs
  rw [coprod.inr_desc_assoc,coprod.inr_desc_assoc,Category.assoc,coprod.inr_desc]
  exact read_injective (finish A)

variable {F : Full C} {u : simplicial (tube A) ⟶ F} {v : target A ⟶ F}

theorem read_start (w : insert A ≫ u = evaluate A ≫ v) :
    (endMap A 0).thenMap (readMap u) =
      (selected A).thenMap (readMap (coprod.inl ≫ v)) := by
  have e := congrArg (fun f => coprod.inl ≫ f) w
  unfold insert evaluate at e
  rw [coprod.inl_desc_assoc,coprod.inl_desc_assoc,Category.assoc] at e
  exact congrArg readMap e

theorem read_finish (w : insert A ≫ u = evaluate A ≫ v) :
    (endMap A 1).thenMap (readMap u) =
      (collapse A).thenMap (readMap (coprod.inr ≫ v)) := by
  have e := congrArg (fun f => coprod.inr ≫ f) w
  unfold insert evaluate at e
  rw [coprod.inr_desc_assoc,coprod.inr_desc_assoc,Category.assoc] at e
  exact congrArg readMap e

end Cylinders
end
end WeakUnits.Geometry.Sites
