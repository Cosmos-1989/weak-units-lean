module
public import Geometry.QuasiLeftExtension
public import Geometry.StrictNerveDerivation

@[expose] public section

/-! # The ordinary adjunction unit survives simplicial localization -/
namespace WeakUnits.Geometry.Sites.SiteKan.Quasi
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Categories (Base)
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi)
open WeakUnits.Geometry.Localization.Derived (Preserves descend raw)
open scoped WeakUnits.Geometry.Sites.PureAmbient
open WeakUnits.Geometry.Localization.Derived (UnitPrism unit_prism point triangle)
open MonoidalCategory
open Joyal.Flow (Adjoint)
open WeakUnits.Geometry.Localization.Derived (transposed adjunction units)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
def leftBase (W : Wide C) : extend W ⊣ underlying W where
  unit :=
    { app := fun x => (Left.strict W).unit.app x.val
      naturality := fun _ _ f => (Left.strict W).unit.naturality f }
  counit :=
    { app := fun y => (Left.strict W).counit.app y.val
      naturality := fun _ _ f => (Left.strict W).counit.naturality f }
  left_triangle_components x := (Left.strict W).left_triangle_components x.val
  right_triangle_components y := (Left.strict W).right_triangle_components y.val

theorem left_adjoints (R : Forms W) :
    ∃ v, UnitPrism (leftBase W).unit (lan R ≫ forget W) v ∧ Adjoint (lan R) (forget W) v :=
  units (leftBase W) (Geometry.Localization.Derived.triangle _ (extends_weak R))
    (Geometry.Localization.Derived.triangle _ (forgets_weak W))

theorem left_component (X : PositiveDiagram W) :
    (leftBase W).unit.app ⟨X⟩ = Extension.standardUnit X := by
  change (Left.strict W).unit.app X = _
  rw [Left.strict,CategoryTheory.Functor.lanAdjunction_unit]

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
