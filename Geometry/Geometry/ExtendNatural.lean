module
public import Geometry.IsomorphicParameters

@[expose] public section

/-! # Descent of arbitrary transformations with inverting endpoints -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn Same interval bit atBit)
variable {X Y Z T K : SSet.{u}}
namespace Image
open SSet.HomotopyCategory (mk)

open Joyal.Prism (atPoint Good endAt)
open Marked (Inverts ExtensionTest)

theorem vertex_end (z : (Δ[1] : SSet.{u}) _⦋0⦌) :
    ∃ j : Fin 2, (Δ[1] : SSet.{u}).δ j.rev (yonedaEquiv (𝟙 Δ[1])) = z := by
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
  refine ⟨i,stdSimplex.obj₀Equiv.injective ?_⟩
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

theorem restrict_point {W : X _⦋1⦌ → Prop} (f : Δ[1] ⊗ X ⟶ T)
    (h : ∀ j, Inverts W (endAt _ j ≫ f)) (z : (Δ[1] : SSet.{u}) _⦋0⦌) :
    Marked.selected W T ((transpose f).app _ z) := by
  obtain ⟨j,rfl⟩ := vertex_end z
  rw [δ_naturality_apply]
  change Marked.selected W T ((diagrams X T).δ j.rev (directed f))
  rw [directed_end,Marked.vertex]
  exact h j

theorem extend_natural {W : X _⦋1⦌ → Prop} {i : X ⟶ Y} (e : ExtensionTest W i)
    [T.Quasicategory] (f : Δ[1] ⊗ X ⟶ T)
    (h : ∀ j, Inverts W (endAt _ j ≫ f)) : ∃ g : Δ[1] ⊗ Y ⟶ T, Δ[1] ◁ i ≫ g = f := by
  let t := fullLift (transpose f) (restrict_point f h)
  obtain ⟨s,a⟩ := e.families t
  refine ⟨untranspose s,?_⟩
  have w := congrArg (fun z => z ≫ Marked.inclusion W T) a
  rw [Category.assoc,Marked.restrict_inclusion] at w
  rw [← untranspose_restrict,w]
  exact untranspose_back _

theorem extend_unit {W : X _⦋1⦌ → Prop} {i : X ⟶ Y} (d : ExtensionTest W i)
    (f : Δ[1] ⊗ X ⟶ Y) (q : Y ⟶ Y) (a : endAt _ 0 ≫ f = i)
    (b : endAt _ 1 ≫ f = i ≫ q) :
    ∃ g : Δ[1] ⊗ Y ⟶ Y, Δ[1] ◁ i ≫ g = f ∧ Related (𝟙 Y) (endAt _ 0 ≫ g) ∧
      Related (endAt _ 1 ≫ g) q := by
  let _ := d.target
  have v : ∀ j, Inverts W (endAt _ j ≫ f) := by
    intro j
    fin_cases j
    · rw [show (⟨0,by decide⟩ : Fin 2) = 0 from rfl,a]
      exact d.arrows
    change Inverts W (endAt _ 1 ≫ f)
    rw [b]
    exact d.arrows.post _
  obtain ⟨g,h⟩ := extend_natural d f v
  refine ⟨g,h,d.unique ?_,d.unique ?_⟩
  · rw [Category.comp_id,← Category.assoc,← Prism.end_map,Category.assoc,h,a]
  rw [← Category.assoc,← Prism.end_map,Category.assoc,h,b]

end Image
end
end WeakUnits.Geometry.Joyal
