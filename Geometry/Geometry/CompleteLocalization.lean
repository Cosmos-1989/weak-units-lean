module
public import Geometry.ReflectionAdjunction

@[expose] public section

/-! # Localization of simplicial spaces at complete Segal equivalences -/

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

abbrev realizeHo : Diagram.{1} ⥤ Local := project ⋙ reflectHo

theorem reflect_map (f : R ⟶ S) :
    inclusionHo.map (realizeHo.map f) = project.map (reflector.map f) := by
  apply (unique_extension R (reflected S)).injective
  let X := project.obj R
  let Y := project.obj S
  let b := bijection X (asLocal Y)
  have eq := b.apply_symm_apply (project.map f ≫ bijection Y (asLocal Y) (𝟙 _))
  refine eq.trans ?_
  change project.map f ≫ project.map (insert S) ≫ 𝟙 _ =
    project.map (insert R) ≫ project.map (reflector.map f)
  rw [Category.comp_id]
  exact (project.map_comp _ _).symm.trans ((congrArg project.map (inclusion.naturality f)).trans
    (project.map_comp _ _))

/-- Test all complete targets on the full simplicial mapping sets. -/
def completeEquivalences : MorphismProperty Diagram.{1} :=
  fun _ _ f => ∀ {Z : Space.{1} 1}, Rezk.Kan.CSS.Complete Z →
    Invertible (Rezk.Kan.restrict (readMap f) Z)

theorem test_iff (f : R ⟶ S) : completeEquivalences f ↔ IsIso (realizeHo.map f) := by
  have h : completeEquivalences f ↔ IsIso (inclusionHo.map (realizeHo.map f)) := by
    rw [reflect_map]
    exact (Rezk.Kan.CSS.complete_iff (readMap f)).symm.trans
      (isIso_write (Rezk.Kan.CSS.map (readMap f))).symm
  exact h.trans ⟨fun k => isIso_of_reflects_iso _ inclusionHo,fun k => inclusionHo.map_isIso _⟩

theorem contains_vertical : verticalEquivalences.{1} ≤ completeEquivalences :=
  fun _ _ f e => (test_iff f).mpr
    (let _ : IsIso (project.map f) := projects f e
     reflectHo.map_isIso _)

theorem contains_local : localEquivalences ≤ completeEquivalences.map project := by
  rintro ⟨R⟩ ⟨S⟩ g d
  obtain ⟨f,rfl⟩ := project.map_surjective (X := R) (Y := S) g
  exact completeEquivalences.map_mem_map project f ((test_iff f).mpr d)

instance : realizeHo.IsLocalization completeEquivalences :=
  Functor.IsLocalization.comp project reflectHo verticalEquivalences localEquivalences
    completeEquivalences (fun _ _ f e => (test_iff f).mp e) contains_vertical contains_local

def standard : completeEquivalences.Localization ≌ Local :=
  CategoryTheory.Localization.equivalenceFromModel realizeHo completeEquivalences

end
end WeakUnits.Geometry.Bisimplicial
