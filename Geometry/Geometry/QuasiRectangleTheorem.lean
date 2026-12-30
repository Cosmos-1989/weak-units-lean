module
public import Geometry.QuasiDensityFamilies
public import Geometry.QuasiLeftExtension

@[expose] public section

/-! # The two Kan computations on simplicial localizations -/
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
open Joyal.Image (Linked at_pre)
open Joyal.Prism (atPoint Good end_map)
open SimplicialHo (Related)
open WeakUnits.Geometry.Localization (isQuasi)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
abbrev locus (P : PositiveDiagram W → Prop) : SSet.{1} := Joyal.full (represented P)

def inclusion (P : PositiveDiagram W → Prop) : locus P ⟶ space W :=
  (Joyal.full (represented P)).ι

theorem Dense.whole {P : PositiveDiagram W → Prop} (d : Dense L P) :
    Related (inclusion P) (inclusion P ≫ restriction L ≫ ran L) := by
  obtain ⟨v,_,h⟩ := d.simultaneous
  exact (h (inclusion P) (fun x => Joyal.full_at x)).2

/-- Both conclusions use a single rectangular indexing site and are stable
under arbitrary changes of the parameter simplicial set. -/
theorem lemma_7_2 (n : ℕ) :
    Dense (Rect.rho n) Right.segal ∧ Dense (PureSite.rectangles n) Right.pureSegal :=
  ⟨dense _ _ (lemma_7_2_intrinsic n).1,dense _ _ (lemma_7_2_intrinsic n).2⟩

theorem lemma_7_3 (n : ℕ) :
    (Extension.standard (site n)).PreservesMonomorphisms ∧
    Geometry.Localization.Derived.Left (extend (site n)) (lan (Forms.thetaForms n)) ∧
    Geometry.Localization.Derived.Left (underlying (site n)) (forget (site n)) ∧
    ∀ (F : PositiveDiagram (site n)) i,
      Fibrewise.Universal (Extension.component (Forms.thetaForms n) F i) :=
  ⟨Extension.preserves (Forms.thetaForms n),lan_derived _,forget_derived _,
    Extension.compare (Forms.thetaForms n)⟩

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
