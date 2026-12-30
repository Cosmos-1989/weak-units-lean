module
public import Geometry.NerveAbsoluteDerivation
public import Geometry.ExactLocalization
public import Geometry.LocalizationPrism

@[expose] public section

/-! # A directed unit on the entire localization with exact component detection -/
namespace WeakUnits.Geometry.Localization.Derived
open CategoryTheory Opposite Categories MonoidalCategory
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Joyal.Flow
open Joyal.Prism (endAt atPoint Good)
open SimplicialHo (named diagrams Related)
open CategoryTheory (nerveMap)
variable {C D : Relative.{1,0}}
variable [(weak C).IsMultiplicative]
    {S : Base C ⥤ Base C} {η : 𝟭 (Base C) ⟶ S} {b : quasi C ⟶ quasi C}
    {v : Δ[1] ⊗ quasi C ⟶ quasi C}

def point (x : Base C) : (quasi C) _⦋0⦌ :=
  (quasiUnit C).app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x)

/-- A directed unit in the localized functor quasicategory, with strict
boundary data and the specified prism on the ordinary source. -/
structure UnitPrism (η : 𝟭 (Base C) ⟶ S) (b : quasi C ⟶ quasi C)
    (v : Δ[1] ⊗ quasi C ⟶ quasi C) : Prop where
  start : endAt _ 0 ≫ v = 𝟙 _
  finish : endAt _ 1 ≫ v = b
  restrict : Δ[1] ◁ quasiUnit C ≫ v = cylinderMap η ≫ quasiUnit C

theorem unit_prism (η : 𝟭 (Base C) ⟶ S) (h : quasiUnit C ≫ b = raw S) :
    ∃ v, UnitPrism η b v := by
  have := isQuasi C
  obtain ⟨p,l,r,a⟩ := extend_prism (C := C) (𝟙 (quasi C)) b (cylinderMap η ≫ quasiUnit C)
    (by rw [← Category.assoc,cylinder_start,Category.comp_id]; rfl)
    (by rw [← Category.assoc,cylinder_end,h]; rfl)
  exact ⟨p,l,r,a⟩

theorem UnitPrism.component (k : UnitPrism η b v) (x : Base C) :
    atPoint v (point x) = (quasiUnit C).app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app x)) := by
  unfold point
  erw [atPoint_precise,k.restrict]
  exact congrArg ((quasiUnit C).app (op ⦋1⦌)) (cylinder_arrow η x)

theorem UnitPrism.detect (k : UnitPrism η b v) (d : ExactMarks C) (x : Base C) :
    Joyal.IsoEdge (X := quasi C) (atPoint v (point x)) ↔ weak C (η.app x) := by
  rw [k.component,← iso_edge,d.homotopy]

end
end WeakUnits.Geometry.Localization.Derived
