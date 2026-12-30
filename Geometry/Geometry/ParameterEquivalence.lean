module
public import Geometry.ParameterComponents

@[expose] public section

/-! # Two parameter tests suffice to find a simplicial homotopy inverse -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named pointIn)
open Joyal (vertices)
variable {K X Y P Q : SSet.{1}} {m : ℕ} {x : Vertices X m} {y : Vertices Y m}
theorem component_pre (f : K ⟶ X) (g : X ⟶ Y) :
    SSet.mapπ₀ ((pre f).app Y) (component g) = component (f ≫ g) := by
  rw [component,component,SSet.mapπ₀_mk,Joyal.vertices_pre]

/-- Testing on the target finds a section up to homotopy and testing
on the source makes it a two-sided inverse. -/
theorem homotopy_equivalence (f : X ⟶ Y)
    (i : Function.Injective (SSet.mapπ₀ ((ihom X).map f)))
    (s : Function.Surjective (SSet.mapπ₀ ((ihom Y).map f))) :
    Large.IsHomotopyEquivalence f := by
  obtain ⟨c,r⟩ := s (component (𝟙 Y))
  obtain ⟨z,rfl⟩ := π₀.mk_surjective c
  obtain ⟨g,rfl⟩ := (vertices Y X).surjective z
  change SSet.mapπ₀ _ (component g) = _ at r
  rw [component_post] at r
  refine ⟨g,component_path (i ?_),component_path r.symm⟩
  rw [component_post,component_post,Category.assoc,← component_pre f (g ≫ f),r,
    component_pre,Category.id_comp,Category.comp_id]

end
end WeakUnits.Geometry.Rectangular.Parameters
