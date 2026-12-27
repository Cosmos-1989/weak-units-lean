module
public import Geometry.MappingVertices

@[expose] public section

/-! # Homotopy classes are precisely the components of the enriched mapping set -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

open SSet
open Rezk.Kan (MapSpace Homotopic name atTime evaluate)
namespace Vertical

theorem point_eq {a b : (maps X Y) _⦋0⦌} (h : π₀.mk (X := maps X Y) a = π₀.mk b) :
    Homotopic (evaluateVertex a) (evaluateVertex b) := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ h => exact connected h.some
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h g => exact h.trans g

theorem class_eq {f g : Tamsamani.Hom X Y} :
    π₀.mk (X := maps X Y) (vertex f) = π₀.mk (vertex g) ↔ Homotopic f g := by
  refine ⟨fun w => point_eq w,?_⟩
  intro h
  induction h with
  | edge a => exact π₀.sound (path a)
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h g => exact h.trans g

end Vertical

variable {A B C : Diagram.{u}}

def point (f : A ⟶ B) : (Mapping A B) _⦋0⦌ := Vertical.vertex (readMap f)

def element (t : (Mapping A B) _⦋0⦌) : A ⟶ B :=
  (counit A).inv ≫ induced (Vertical.evaluateVertex t) ≫ (counit B).hom

def elements (A B : Diagram.{u}) : (A ⟶ B) ≃ (Mapping A B) _⦋0⦌ where
  toFun := point
  invFun := element
  left_inv _ := rfl
  right_inv t := (Vertical.vertices _ _).apply_symm_apply t

def component (f : A ⟶ B) : π₀ (Mapping A B) := π₀.mk (point f)

theorem component_iff {f g : A ⟶ B} :
    component f = component g ↔ Homotopic (readMap f) (readMap g) :=
  Vertical.class_eq

theorem component_surjective (A B : Diagram.{u}) :
    Function.Surjective (component (A := A) (B := B)) := by
  intro x
  obtain ⟨t,rfl⟩ := π₀.mk_surjective x
  obtain ⟨f,rfl⟩ := (elements A B).surjective t
  exact ⟨f,rfl⟩

theorem component_pre (f : A ⟶ B) (g : B ⟶ C) :
    mapπ₀ (pre f C) (component g) = component (f ≫ g) := rfl

theorem component_post (f : A ⟶ B) (g : B ⟶ C) :
    mapπ₀ (post A g) (component f) = component (f ≫ g) := rfl

end
end WeakUnits.Geometry.Bisimplicial
