module
public import Geometry.QuasiRectangleTheorem
public import Geometry.QuasiSiteAdjunction
public import Geometry.QuasiLanAdjunction
public import Geometry.AdjunctionOnAllDiagrams

@[expose] public section

/-! # A shared counit in rectangular density and full faithfulness into dense families -/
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
open Joyal.Flow (Diag push Moves)
open SimplicialHo (named)

variable {K : SSet.{1}} {P : PositiveDiagram W → Prop}

theorem Dense.adj {P : PositiveDiagram W → Prop} (h : Dense L P) :
    ∃ v ε, UnitPrism (density L) (restriction L ≫ ran L) v ∧
      Joyal.Flow.Triangles (restriction L) (ran L) v ε ∧
      ∀ {K : SSet.{1}} (Y : K ⟶ space W), (∀ k, represented P (Y.app _ k)) →
        Joyal.Prism.Good (Δ[1] ◁ Y ≫ v) := by
  have := isQuasi (presheaves W)
  have := isQuasi (presheaves V)
  obtain ⟨v,p,a⟩ := h.simultaneous
  obtain ⟨ε,d⟩ := (prism_adj L p).triangles
  exact ⟨v,ε,p,d,fun _ k => (a _ k).1⟩

/-- The target may vary over the entire parameter and the source is unrestricted. -/
theorem Dense.bijective (h : Dense L P)
    (X : Diag K (space W)) (Y : K ⟶ space W) (e : ∀ k, represented P (Y.app _ k)) :
    Function.Bijective ((push K (restriction L)).map (X := X) (Y := named Y)) := by
  have := isQuasi (presheaves W)
  obtain ⟨_,_,_,t,d⟩ := h.adj L
  obtain ⟨a,g,_⟩ := t.on_diagrams K
  exact bijective_of_unit a _ _ ((g.iso Y).mpr (d Y e))

theorem left_triangles (R : Forms W) :
    ∃ v ε, UnitPrism (leftBase W).unit (lan R ≫ forget W) v ∧
      Joyal.Flow.Triangles (lan R) (forget W) v ε := by
  have := isQuasi (presheaves W)
  have := isQuasi (fullSite C)
  obtain ⟨v,h,a⟩ := left_adjoints R
  obtain ⟨ε,t⟩ := a.triangles
  exact ⟨v,ε,h,t⟩

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
