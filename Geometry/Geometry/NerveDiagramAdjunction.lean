module
public import Geometry.NerveWhiskering

@[expose] public section

/-! # Strict adjunctions on categories of simplicial diagrams -/
namespace WeakUnits.Geometry.Joyal.Flow.Nerve
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial
noncomputable section
variable {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    {F G H : A ⥤ B}
open CategoryTheory (nerve nerveMap ComposableArrows)
open WeakUnits.Geometry.Localization (cylinderMap cylinder_start cylinder_end)
open Joyal.Prism (endAt)
variable {L : A ⥤ B} {R : B ⥤ A}

theorem triangles (d : L ⊣ R) :
    Triangles (nerveMap L) (nerveMap R) (cylinderMap d.unit) (cylinderMap d.counit) := by
  refine ⟨cylinder_start _,cylinder_end _,cylinder_start _,cylinder_end _,?_,?_⟩
  · rw [post,pre,← identity]
    have e : Functor.whiskerRight d.unit L ≫ Functor.whiskerLeft L d.counit =
        𝟙 L := NatTrans.ext (funext d.left_triangle_components)
    exact e ▸ triangle (Functor.whiskerRight d.unit L) (Functor.whiskerLeft L d.counit)
  · rw [pre,post,← identity]
    have e : Functor.whiskerLeft R d.unit ≫ Functor.whiskerRight d.counit R =
        𝟙 R := NatTrans.ext (funext d.right_triangle_components)
    exact e ▸ triangle (Functor.whiskerLeft R d.unit) (Functor.whiskerRight d.counit R)

/-- Precomposition by the right adjoint is left adjoint to precomposition
by the left adjoint. The target can be any simplicial set. -/
theorem adjoint (d : L ⊣ R) (T : SSet.{1}) :
    ∃ a : pull (nerveMap R) T ⊣ pull (nerveMap L) T,
      Acts (cylinderMap d.unit) a.unit ∧ Acts (cylinderMap d.counit) a.counit :=
  (triangles d).adjunction T

end
end WeakUnits.Geometry.Joyal.Flow.Nerve
