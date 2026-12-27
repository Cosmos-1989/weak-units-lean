module
public import Geometry.ProjectLocalization
public import Geometry.RelativeFamilies
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Localization.Composition

@[expose] public section

/-! # Reflection onto complete Segal spaces in the vertical homotopy category -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

open SSet
variable {A B C D : Diagram.{u}}

open Rezk.Kan (Invertible Homotopic atEnd evaluate)
open Tamsamani.Transfer (cylinder)
universe w z

variable {R S T : Diagram.{1}}

theorem pre_bijective (f : R ⟶ S) (k : Invertible (Rezk.Kan.restrict (readMap f) (read T))) :
    Function.Bijective (fun a : project.obj S ⟶ project.obj T => project.map f ≫ a) := by
  constructor
  · intro a b e
    obtain ⟨v,rfl⟩ := project.map_surjective a
    obtain ⟨w,rfl⟩ := project.map_surjective b
    exact (identified v w).mpr (Rezk.Kan.restrict_injective k
      ((identified (f ≫ v) (f ≫ w)).mp
        ((project.map_comp _ _).trans (e.trans (project.map_comp _ _).symm))))
  intro a
  obtain ⟨v,rfl⟩ := project.map_surjective a
  obtain ⟨w,e⟩ := Rezk.Kan.restrict_surjective k (readMap v)
  let u := (counit S).inv ≫ induced w ≫ (counit T).hom
  exact ⟨project.map u,(project.map_comp f u).symm.trans ((identified _ _).mpr e.symm)⟩

theorem unique_extension (R : Diagram.{1}) (d : Complete S) :
    Function.Bijective (fun f : project.obj (reflection R) ⟶ project.obj S =>
      project.map (insert R) ≫ f) :=
  pre_bijective _ (((rlp _ _).mp (universal R d)).invertible)

def completeSpaces : ObjectProperty Ho.{1} := fun X => Complete X.val

abbrev Local := completeSpaces.FullSubcategory
abbrev inclusionHo : Local ⥤ Ho.{1} := completeSpaces.ι

def asLocal (X : Ho.{1}) : Local := ⟨project.obj (reflection X.val),reflected _⟩

def bijection (X : Ho.{1}) (Y : Local) :
    (asLocal X ⟶ Y) ≃ (X ⟶ inclusionHo.obj Y) :=
  completeSpaces.fullyFaithfulι.homEquiv.trans
    (Equiv.ofBijective _ (unique_extension X.val (S := Y.obj.val) Y.property))

theorem natural_right (X : Ho.{1}) (Y Y' : Local) (g : Y ⟶ Y') (h : asLocal X ⟶ Y) :
    bijection X Y' (h ≫ g) = bijection X Y h ≫ inclusionHo.map g :=
  (Category.assoc (project.map (insert X.val)) h.hom g.hom).symm

def reflectHo : Ho.{1} ⥤ Local :=
  CategoryTheory.Adjunction.leftAdjointOfEquiv (G := inclusionHo) bijection natural_right

def reflectionAdjunction : reflectHo ⊣ inclusionHo :=
  CategoryTheory.Adjunction.adjunctionOfEquivLeft (G := inclusionHo) bijection natural_right

def localEquivalences : MorphismProperty Ho.{1} :=
  (MorphismProperty.isomorphisms Local).inverseImage reflectHo

instance : reflectHo.IsLocalization localEquivalences := reflectionAdjunction.isLocalization

end
end WeakUnits.Geometry.Bisimplicial
