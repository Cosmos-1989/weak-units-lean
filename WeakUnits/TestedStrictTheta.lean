module
public import WeakUnits.TestedGridComparison

@[expose] public section

/-! # The same strict functors through all three comparison equivalences -/
namespace WeakUnits.Theta.Direct.Tested
open Cells.Algebraic
open Tamsamani (Space)
open Tamsamani.Recursive.Essential (tupleSets)
open Ordinary (RelFun)
open Rezk.Kan Rezk.Kan.MG Rezk.Kan.MG.Universal
open Grid
open Positive.Rect.Direct (models)
noncomputable section
variable {F : RelFun source (spaces 4)} {G : RelFun (spaces 4) source}
/-- The choice of the two functors precedes the choice of all four
localizations. Every lift of the direct tuple comparison is represented
by the composite through the complete grid, in both directions. -/
def ThroughGrid (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source) : Prop :=
  ∀ {A B L Z : Space.{1} 1}
    {i : Tamsamani.Hom (ordinary source) A}
    {j : Tamsamani.Hom (ordinary (spaces 4)) B}
    {l : Tamsamani.Hom (ordinary (models 4)) L}
    {k : Tamsamani.Hom (ordinary (tupleSets.{0} 4)) Z},
    Localizes i → Localizes j → Localizes l → Localizes k →
    ∃ (p : LiftPair F G i j) (q : LiftPair (restrictGrid 4) (extendGrid 4) j l)
      (r : LiftPair (completeGrid 4) (components 4) k l),
      (∃ t : LiftPair (tuples F) (sectionOf G) i k,
        t.f = (p.f.comp q.f).comp r.g ∧ t.g = (r.f.comp q.g).comp p.g) ∧
      ∀ t : LiftPair (tuples F) (sectionOf G) i k,
        Homotopic t.f ((p.f.comp q.f).comp r.g) ∧ Homotopic t.g ((r.f.comp q.g).comp p.g)

theorem realizes (h : Presentation F G) : ThroughGrid F G := by
  intro A B L Z i j l k u v x w
  obtain ⟨p⟩ := theorem_1_2 h u v
  obtain ⟨q,r,⟨m,a,b⟩,_⟩ := grid_factorization v x w
  refine ⟨p,q,r,⟨p.comp m,?_,?_⟩,?_⟩
  · exact congrArg (Tamsamani.Hom.comp p.f) a
  · exact congrArg (fun f => Tamsamani.Hom.comp f p.g) b
  intro t
  have e := t.agreement (p.comp m) u w
  change Homotopic t.f (p.f.comp m.f) ∧ Homotopic t.g (m.g.comp p.g) at e
  rw [a,b] at e
  exact e

theorem strict_comparison :
    ∃ (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source),
      Presentation F G ∧ ThroughGrid F G := by
  obtain ⟨F,G,h⟩ := strict_theta
  exact ⟨F,G,h,realizes h⟩

theorem any_realization (R : UniversalRealization) : ThroughGrid R.functor backward :=
  realizes R.presentation

end
end WeakUnits.Theta.Direct.Tested
