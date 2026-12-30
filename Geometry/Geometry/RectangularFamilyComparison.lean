module
public import Geometry.DenseMappingSpace
public import Geometry.UnitMappingEquivalence

@[expose] public section

/-! # Equivalences on mapping spaces into arbitrary coherent families of Segal presheaves -/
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
open WeakUnits.Geometry.Localization (isQuasi)
open Rectangular (onPair)
open SimplicialHo (diagrams)
open Bisimplicial.SegalFibre (Detected)

theorem Dense.families {P : PositiveDiagram W → Prop} (d : Dense L P)
    {K : SSet.{1}} (a : (diagrams K (space W)) _⦋0⦌) (b : K ⟶ space W)
    (e : ∀ k, represented P (b.app _ k)) :
    Detected (onPair ((ihom K).map (restriction L)) a (Joyal.vertices _ _ b)) := by
  have := isQuasi (presheaves W)
  have := isQuasi (presheaves V)
  obtain ⟨_,_,_,t,p⟩ := d.adj L
  exact t.mapping_family a b (p b e)

/-- The specified comparison on mapping spaces of arbitrary diagrams
induces the detected maps on every based homotopy group. -/
def FamilyComparison (P : PositiveDiagram W → Prop) :=
  ∀ {K : SSet.{1}} (a : (diagrams K (space W)) _⦋0⦌) (b : K ⟶ space W),
    (∀ k, represented P (b.app _ k)) →
    Detected (onPair ((ihom K).map (restriction L)) a (Joyal.vertices _ _ b))

theorem rectangular_families (n : ℕ) :
    FamilyComparison (Rect.rho n) Right.segal ∧
    FamilyComparison (PureSite.rectangles n) Right.pureSegal :=
  ⟨fun {_} a b => (lemma_7_2 n).1.families _ a b,fun {_} a b => (lemma_7_2 n).2.families _ a b⟩

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
