module
public import Geometry.NerveDirectedTriangle

@[expose] public section

/-! # Whiskering and identity laws for the directed nerve -/
namespace WeakUnits.Geometry.Joyal.Flow.Nerve
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial
noncomputable section
variable {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    {F G H : A ⥤ B}
open CategoryTheory (nerve nerveMap ComposableArrows)
open WeakUnits.Geometry.Localization (cylinderMap cylinder_start cylinder_end)
open Joyal.Prism (endAt)
theorem identity (F : A ⥤ B) :
    cylinderMap (𝟙 F) = Joyal.Inv.stay (nerve A) ≫ nerveMap F := by
  change simplex (ComposableArrows.mk₁ (𝟙 F)) = _
  rw [← CategoryTheory.nerve.σ₀_mk₀_eq]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨c,s⟩
  refine Functor.hext (fun _ => rfl) ?_
  intro i j f
  apply heq_of_eq
  exact Category.id_comp _

theorem pre (a : F ⟶ G) (P : C ⥤ A) :
    Δ[1] ◁ nerveMap P ≫ cylinderMap a = cylinderMap (Functor.whiskerLeft P a) := by
  let U := (Functor.whiskeringLeft C A B).obj P
  change _ = simplex (ComposableArrows.mk₁ (U.map a))
  rw [← CategoryTheory.nerveMap_app_mk₁]
  rfl

theorem post (a : F ⟶ G) (Q : B ⥤ C) :
    cylinderMap a ≫ nerveMap Q = cylinderMap (Functor.whiskerRight a Q) := by
  let U := (Functor.whiskeringRight A B C).obj Q
  change _ = simplex (ComposableArrows.mk₁ (U.map a))
  rw [← CategoryTheory.nerveMap_app_mk₁]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨c,s⟩
  refine Functor.hext (fun _ => rfl) ?_
  intro i j f
  apply heq_of_eq
  exact Q.map_comp _ _

end
end WeakUnits.Geometry.Joyal.Flow.Nerve
