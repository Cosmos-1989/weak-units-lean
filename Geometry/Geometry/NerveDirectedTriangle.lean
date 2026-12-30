module
public import Geometry.DirectedAdjunction
public import Geometry.NerveTransformation

@[expose] public section

/-! # Composing two ordinary transformations gives a directed triangle of nerves -/
namespace WeakUnits.Geometry.Joyal.Flow.Nerve
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial
noncomputable section
variable {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    {F G H : A ⥤ B}
open CategoryTheory (nerve nerveMap ComposableArrows)
open WeakUnits.Geometry.Localization (cylinderMap cylinder_start cylinder_end)
open Joyal.Prism (endAt)
def simplex {n : ℕ} (s : ComposableArrows (A ⥤ B) n) :
    Δ[n] ⊗ nerve A ⟶ nerve B where
  app _ := ↾fun z => ((SimplexCategory.toCat.map
    (SSet.stdSimplex.objEquiv z.1)).toFunctor.prod' z.2) ⋙ Functor.uncurry.obj s
  naturality _ _ _ := rfl

theorem face_map (s : ComposableArrows (A ⥤ B) 2) (i : Fin 3) :
    SSet.stdSimplex.δ i ▷ nerve A ≫ simplex s =
      simplex ((nerve (A ⥤ B)).δ i s) := rfl

theorem triangle (a : F ⟶ G) (b : G ⟶ H) :
    Triangle (cylinderMap a) (cylinderMap b) (cylinderMap (a ≫ b)) := by
  refine ⟨simplex (ComposableArrows.mk₂ a b),?_,?_,?_⟩
  · rw [face_map,CategoryTheory.nerve.δ₂_mk₂_eq]; rfl
  · rw [face_map,CategoryTheory.nerve.δ₀_mk₂_eq]; rfl
  · rw [face_map,CategoryTheory.nerve.δ₁_mk₂_eq]; rfl

end
end WeakUnits.Geometry.Joyal.Flow.Nerve
