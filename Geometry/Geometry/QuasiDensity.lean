module
public import Geometry.QuasiSiteExtension
public import Geometry.LocalizedUnitPrism

@[expose] public section

/-! # Rectangular density as an exact component test on the localized presheaf category -/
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
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
abbrev both := restrictDiagram L ⋙ resolve V ⋙ strictRan L

def density : 𝟭 _ ⟶ both L where
  app x := mapToRan L x.val
  naturality _ _ f := (Right.totalUnit L).naturality f

theorem factors :
    quasiUnit (presheaves W) ≫ restriction L ≫ ran L = raw (both L) := by
  unfold restriction ran
  rw [← Category.assoc,Geometry.Localization.Derived.triangle,raw,Category.assoc,Geometry.Localization.Derived.triangle]
  rfl

theorem prism : ∃ v, UnitPrism (density L) (restriction L ≫ ran L) v :=
  unit_prism _ (factors L)

abbrev parameter (W : Wide C) := Δ[1] ⊗ quasi (presheaves W)

def vertex (X : PositiveDiagram W) := point (C := presheaves W) ⟨X⟩

theorem density_iff {v : parameter W ⟶ quasi (presheaves W)}
    (p : UnitPrism (density L) (restriction L ≫ ran L) v) (X : PositiveDiagram W) :
    Joyal.IsoEdge (X := quasi (presheaves W)) (Joyal.Prism.atPoint v (vertex X)) ↔
      Right.satisfies L X :=
  (p.detect (PureAmbient.detects W) ⟨X⟩).trans (weak_iff (mapToRan L X)).symm

theorem coherent_iff (X : PositiveDiagram W) :
    Right.satisfies L X ↔
      ∃ t : SSet.coherentIso ⟶ quasi (presheaves W),
        t.app _ SSet.coherentIso.hom.edge = (quasiUnit (presheaves W)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((density L).app ⟨X⟩)) :=
  (weak_iff (mapToRan L X)).trans ((PureAmbient.detects W).coherent ((density L).app ⟨X⟩))

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
