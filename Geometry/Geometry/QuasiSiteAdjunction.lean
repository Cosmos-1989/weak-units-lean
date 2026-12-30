module
public import Geometry.QuasiDensityFamilies
public import Geometry.NerveDerivedAdjunction

@[expose] public section

/-! # The rectangular density prism is a unit for every quasicategory target -/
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
open WeakUnits.Geometry.Localization.Derived (transposed adjunction)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
/-- The ordinary adjunction on the base categories used for the nerves. -/
def baseAdj : restrictDiagram L ⊣ strictRan L where
  unit :=
    { app := fun x => (strict L).unit.app x.val
      naturality := fun _ _ f => (strict L).unit.naturality f }
  counit :=
    { app := fun y => (strict L).counit.app y.val
      naturality := fun _ _ f => (strict L).counit.naturality f }
  left_triangle_components x := (strict L).left_triangle_components x.val
  right_triangle_components y := (strict L).right_triangle_components y.val

theorem density_transpose :
    density L = transposed (baseAdj L) (resolveUnit V) :=
  NatTrans.ext (funext fun x => transpose_unit L x.val)

theorem prism_adj {v : parameter W ⟶ space W}
    (p : UnitPrism (density L) (restriction L ≫ ran L) v) :
    Adjoint (restriction L) (ran L) v := by
  rw [density_transpose] at p
  exact adjunction (baseAdj L) (resolveUnit V)
    (Geometry.Localization.Derived.triangle _ (restricts L))
    (Geometry.Localization.Derived.triangle _ (computes L)) unit_weak (stable L) p

theorem adjoints : ∃ v, UnitPrism (density L) (restriction L ≫ ran L) v ∧
    Adjoint (restriction L) (ran L) v := by
  obtain ⟨v,h⟩ := prism L
  exact ⟨v,h,prism_adj L h⟩

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
