module
public import Geometry.LocalizedTargetDetection

@[expose] public section

/-! # Dwyer–Kan equivalence is detected by a natural equivalence after localization -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}

open Joyal.Marked (Inverts IsLocalization ExtensionTest boxes)
open Joyal.Nerves (mark)
open Joyal.Reversal (oppositeUnit nerve_localizes nerve_test)
open MonoidalCategory
open SimplicialHo (Related diagrams)
open scoped Simplicial
variable {J : Type 1} [Category.{0} J] {V : MorphismProperty J}
    {E : J ⥤ PositiveDiagram n} {F G : Pairs n ⥤ SSet.{0}}
    {A B T : SSet.{1}} {p : nerve J ⟶ A} {j : nerve (Targets n) ⟶ B}
    {l : nerve SSet.{0} ⟶ T}
open CategoryTheory.ComposableArrows (mk₀ mk₁)
open Joyal (IsoEdge transpose)
variable {x y : J}
open Cells.Native
open scoped WeakUnits.Geometry.RecursiveEnrichment
theorem opposite_value (p : nerve J ⟶ A) (f : x ⟶ y) :
    (oppositeUnit p).app (op ⦋1⦌) (mk₁ f.op) =
      SSet.opObjEquiv.symm (p.app (op ⦋1⦌) (mk₁ f)) := by
  have e : SSet.opObjEquiv ((Joyal.Reversal.nerveIso J).hom.app (op ⦋1⦌) (mk₁ f.op)) =
      mk₁ f := by
    exact (ComposableArrows.mk₁_hom (C := J) (SSet.opObjEquiv
      ((Joyal.Reversal.nerveIso J).hom.app (op ⦋1⦌) (mk₁ f.op)))).symm
  exact congrArg (fun z => (SSet.opObjEquiv (X := A)).symm (p.app (op ⦋1⦌) z)) e

def represents [V.IsMultiplicative] (r : Diagram E V) (s : Test F) :=
  transpose (entry r.family s)

theorem Diagram.detects [V.IsMultiplicative] (r : Diagram E V) (u : ExactSource E V)
    (s : Test F) (f : x ⟶ y) :
    V f ↔ IsoEdge (X := diagrams (localTargets n) Spaces)
      ((represents r s).app (op ⦋1⦌) (SSet.opObjEquiv.symm
        ((Joyal.Nerves.unit V).app (op ⦋1⦌) (mk₁ f)))) := by
  have w := detect_transformation (p := Joyal.Nerves.unit V) u s
    (Joyal.Nerves.localization (targetWeak n)) (Joyal.Nerves.localization Small.weak)
    (g := entry r.family s)
    (by rw [Lifts,r.restrict]; exact SimplicialHo.Related.refl _) f
  rw [opposite_value] at w
  exact w

theorem detects_DK_localized {P Q : Enrichment.Category n}
    (f : Enrichment.Functor P Q) {R : Pairs (n+1) ⥤ SSet.{0}} (s : Test R) :
    f.DK ↔ IsoEdge (X := diagrams (localTargets (n+1)) Spaces)
      ((represents (realizedDiagram n) s).app (op ⦋1⦌) (SSet.opObjEquiv.symm
        ((Joyal.Nerves.unit (inputMarks n)).app (op ⦋1⦌)
          (mk₁ (C := Categories.Base (Enrichment.relative n)) (X₀ := ⟨P⟩) (X₁ := ⟨Q⟩) f)))) :=
  Diagram.detects (J := Categories.Base (Enrichment.relative n))
    (V := inputMarks n) (E := enriched n) (x := ⟨P⟩) (y := ⟨Q⟩)
    (realizedDiagram n) (exact_enriched n) s f

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
