module
public import Geometry.ProjectionInvariance

@[expose] public section

/-! # The component projection is Mathlib localization at vertical homotopy equivalences -/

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

variable {T : Type w} [Category.{z} T] (F : Diagram.{u} ⥤ T)
    (h : verticalEquivalences.IsInvertedBy F)

def through (h : verticalEquivalences.IsInvertedBy F) : Ho.{u} ⥤ T where
  obj X := F.obj X.val
  map {X Y} f := F.map (project.preimage (X := X.val) (Y := Y.val) f)
  map_id X := by
    refine Eq.trans (descends F h (g := 𝟙 X.val) ?_) (F.map_id _)
    erw [project.map_preimage,project.map_id]
    rfl
  map_comp {X Y Z} f g := by
    rw [← F.map_comp]
    apply descends F h
    erw [project.map_comp,project.map_preimage,project.map_preimage,project.map_preimage]
    rfl

theorem through_map (f : A ⟶ B) : (through F h).map (project.map f) = F.map f :=
  descends F h (project.map_preimage _)

theorem strict (F : Diagram.{u} ⥤ T) (h : verticalEquivalences.IsInvertedBy F) :
    project ⋙ through F h = F :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (through_map F h f))

theorem determined (F G : Ho.{u} ⥤ T) (e : project ⋙ F = project ⋙ G) : F = G := by
  refine CategoryTheory.Functor.ext (fun X => Functor.congr_obj e X.val) ?_
  rintro ⟨A⟩ ⟨B⟩ f
  obtain ⟨g,rfl⟩ := project.map_surjective (X := A) (Y := B) f
  exact Functor.congr_hom e g

def universalProjection (T : Type w) [Category.{z} T] :
    CategoryTheory.Localization.StrictUniversalPropertyFixedTarget project.{u} verticalEquivalences T where
  inverts := projects
  lift := through
  fac := strict
  uniq := determined

instance : project.{u}.IsLocalization verticalEquivalences :=
  Functor.IsLocalization.mk' _ _ (universalProjection _) (universalProjection _)

end
end WeakUnits.Geometry.Bisimplicial
