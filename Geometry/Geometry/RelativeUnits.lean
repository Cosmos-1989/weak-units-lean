module
public import Geometry.FullImage
public import Geometry.NerveTransformation
public import Geometry.InvertingRestriction

@[expose] public section

/-! # Descending the unit of a relative reflection through the marked nerve -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open Joyal.Image (Linked Range Onto)
open Joyal.Prism (atPoint endAt Good)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
open Joyal.Image (FullImage Essential into incl)

variable (R : RelFun C D) (I : RelFun D C)

abbrev UnitTransformation (R : RelFun C D) (I : RelFun D C) :=
  𝟭 (Base C) ⟶ (localizer R).functor ⋙ (localizer I).functor

def unitPrism (t : UnitTransformation R I) : Δ[1] ⊗ original C ⟶ quasi C :=
  cylinderMap t ≫ quasiUnit C

theorem descended (t : UnitTransformation R I) :
    ∃ p : Δ[1] ⊗ quasi C ⟶ quasi C, Δ[1] ◁ quasiUnit C ≫ p = unitPrism R I t ∧
      Related (𝟙 _) (endAt _ 0 ≫ p) ∧
      Related (endAt _ 1 ≫ p) (inducedQuasi R ≫ inducedQuasi I) := by
  apply Joyal.Image.extend_unit (extension_test C)
  · rw [unitPrism,← Category.assoc,cylinder_start]
    exact Category.id_comp _
  rw [unitPrism,← Category.assoc,cylinder_end,← Category.assoc (quasiUnit C),
    quasiUnit_natural,Category.assoc,quasiUnit_natural]
  exact Category.assoc (originalMap R) (originalMap I) _

omit [(weak D).IsMultiplicative] in
theorem at_unit (t : UnitTransformation R I) (x : Base C) :
    atPoint (unitPrism R I t) (CategoryTheory.nerveEquiv.symm x) =
      (quasiUnit C).app (op ⦋1⦌) (ComposableArrows.mk₁ (t.app x)) :=
  congrArg ((quasiUnit C).app (op ⦋1⦌)) (cylinder_arrow t x)

omit [(weak D).IsMultiplicative] in
theorem at_unit_weak (t : UnitTransformation R I) (x : Base C) (h : weak C (t.app x)) :
    Joyal.IsoEdge (X := quasi C) (atPoint (unitPrism R I t) (CategoryTheory.nerveEquiv.symm x)) := by
  rw [at_unit]
  exact (isLocalization C).arrows _ h

theorem relative_unit (t : UnitTransformation R I) (h : ∀ x, weak C (t.app x)) :
    Related (𝟙 (quasi C)) (inducedQuasi R ≫ inducedQuasi I) := by
  let _ := isQuasi C
  obtain ⟨p,e,l,r⟩ := descended R I t
  have v : Good p := by
    apply (Joyal.Image.onto_test (Joyal.Image.localization_onto (extension_test C)) p).mp
    rw [e]
    intro x
    obtain ⟨x,rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective x
    exact at_unit_weak R I t x (h x)
  exact Joyal.Image.join l (Joyal.Image.join (Joyal.Inv.related p v) r)

theorem on_models (t : UnitTransformation R I)
    (h : ∀ y, weak C (t.app ((localizer I).functor.obj y)))
    {p : Δ[1] ⊗ quasi C ⟶ quasi C} (e : Δ[1] ◁ quasiUnit C ≫ p = unitPrism R I t) :
    Good (Δ[1] ◁ inducedQuasi I ≫ p) := by
  let _ := isQuasi C
  apply (Joyal.Image.onto_test (Joyal.Image.localization_onto (extension_test D)) _).mp
  intro y
  rw [Joyal.Image.at_pre,Joyal.Image.at_pre]
  change Joyal.IsoEdge (X := quasi C) (atPoint p ((quasiUnit D ≫ inducedQuasi I).app _ y))
  rw [quasiUnit_natural]
  obtain ⟨y,rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective y
  have u := at_unit_weak R I t ((localizer I).functor.obj y) (h y)
  erw [← e,Joyal.Image.at_pre (quasiUnit C) p] at u
  change Joyal.IsoEdge (X := quasi C) (atPoint p ((quasiUnit C).app (op ⦋0⦌)
    ((originalMap I).app (op ⦋0⦌) (ComposableArrows.mk₀ y))))
  erw [CategoryTheory.nerveMap_app_mk₀ (localizer I).functor y]
  exact u

end
end WeakUnits.Geometry.Localization
