module
public import Geometry.RectangularFamilyComparison
public import Geometry.MappingAdjunctionFamilies

@[expose] public section

/-! # Both derived Kan adjunctions on mapping spaces in every dimension -/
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
open Rectangular.Parameters (OnAllDiagrams on_all)
open Joyal.Flow (Triangles)
open Rect (rho)

def RectangularAdjunction :=
  ∃ v ε, UnitPrism (density L) (restriction L ≫ ran L) v ∧
    Triangles (restriction L) (ran L) v ε ∧ OnAllDiagrams (restriction L) (ran L) v

theorem rectangular_adjunction : RectangularAdjunction L := by
  have := isQuasi (presheaves W)
  have := isQuasi (presheaves V)
  obtain ⟨v,p,h⟩ := adjoints L
  obtain ⟨ε,t⟩ := h.triangles
  exact ⟨v,ε,p,t,on_all t⟩

theorem left_mapping (R : Forms W) :
    ∃ v ε, UnitPrism (leftBase W).unit (lan R ≫ forget W) v ∧
      Triangles (lan R) (forget W) v ε ∧ OnAllDiagrams (lan R) (forget W) v := by
  have := isQuasi (presheaves W)
  have := isQuasi (fullSite C)
  obtain ⟨v,ε,p,t⟩ := left_triangles R
  exact ⟨v,ε,p,t,on_all t⟩

theorem kan_comparisons (n : ℕ) :
    RectangularAdjunction (rho n) ∧ RectangularAdjunction (PureSite.rectangles n) ∧
    FamilyComparison (rho n) Right.segal ∧
    FamilyComparison (PureSite.rectangles n) Right.pureSegal ∧
    ∃ v ε, UnitPrism (leftBase (site n)).unit
      (lan (Forms.thetaForms n) ≫ forget (site n)) v ∧
      Triangles (lan (Forms.thetaForms n)) (forget (site n)) v ε ∧
      OnAllDiagrams (lan (Forms.thetaForms n)) (forget (site n)) v :=
  ⟨rectangular_adjunction _,rectangular_adjunction _,(rectangular_families n).1,
    (rectangular_families n).2,left_mapping _⟩

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
