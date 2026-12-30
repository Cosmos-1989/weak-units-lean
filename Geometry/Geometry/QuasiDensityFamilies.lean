module
public import Geometry.QuasiDensity
public import Geometry.IsomorphicParameters

@[expose] public section

/-! # Recovery of all homotopy-coherent families with dense fibres -/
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
abbrev space (W : Wide C) := quasi (presheaves W)

/-- Objects are allowed up to equivalence, independently at each vertex. -/
def represented (P : PositiveDiagram W → Prop) (x : (space W) _⦋0⦌) : Prop :=
  ∃ A, P A ∧ Linked (X := space W) (vertex A) x

variable {K : SSet.{1}} {v : parameter W ⟶ space W}

theorem on_diagrams (p : UnitPrism (density L) (restriction L ≫ ran L) v)
    (P : PositiveDiagram W → Prop) (h : ∀ A, P A → Right.Computation L A)
    (f : K ⟶ space W) (k : ∀ x, represented P (f.app _ x)) :
    Good (Δ[1] ◁ f ≫ v) := by
  have := isQuasi (presheaves W)
  intro x
  obtain ⟨A,a,e⟩ := k x
  rw [at_pre]
  exact (e.atPoint v).mp ((density_iff L p A).mpr (h A a).comparison)

theorem recovered (p : UnitPrism (density L) (restriction L ≫ ran L) v)
    (f : K ⟶ space W) (h : Good (Δ[1] ◁ f ≫ v)) :
    Related f (f ≫ restriction L ≫ ran L) := by
  have := isQuasi (presheaves W)
  have e := Joyal.Inv.related _ h
  rw [← Category.assoc,end_map,Category.assoc,p.start,Category.comp_id,
    ← Category.assoc,end_map,Category.assoc,p.finish] at e
  exact e

/-- One prism computes the comparison for every simplicial parameter. -/
structure Dense (P : PositiveDiagram W → Prop) : Prop where
  left : Geometry.Localization.Derived.Left (restrictDiagram L) (restriction L)
  right : Geometry.Localization.Derived.Right (resolveUnit V) (strictRan L) (ran L)
  simultaneous : ∃ v, UnitPrism (density L) (restriction L ≫ ran L) v ∧
    ∀ {K : SSet.{1}} (f : K ⟶ space W), (∀ x, represented P (f.app _ x)) →
      Good (Δ[1] ◁ f ≫ v) ∧ Related f (f ≫ restriction L ≫ ran L)

theorem dense (P : PositiveDiagram W → Prop) (h : ∀ A, P A → Right.Computation L A) :
    Dense L P := by
  obtain ⟨v,p⟩ := prism L
  refine ⟨restrict_derived L,ran_derived L,v,p,?_⟩
  intro K f k
  have g := on_diagrams L p P h f k
  exact ⟨g,recovered L p f g⟩

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
