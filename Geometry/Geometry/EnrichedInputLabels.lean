module
public import Geometry.CylinderExactComparison
public import Geometry.CompletedEnrichedTheorem

@[expose] public section

/-! # Detecting representatives in the original target by all their named fibres -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Enrichment.Reconstruction (built onFunctor)
open GlobularCylinder (weakUnits)
open RecognitionTest (ExactCells)
noncomputable section
variable {n : ℕ} {A : Enrichment.Category n} {Y : Full (theta (n+1))}

def transported (A : Enrichment.Category n) (f : target A ⟶ Y) :
    Recognition.Family (built A).val (fun _ => read Y) :=
  CellLabels.transported (built A).val (Y := fun _ => Y) (fun _ => f)

theorem exact_iff (c : Complete Y) (t : Truncated Y) (f : target A ⟶ Y) :
    ExactCells (built A).val (transported A f) ↔ pointwise _ f := by
  have h := CellLabels.transported_iff (built A).val (Y := fun _ => Y) (fun _ => f)
    (fun _ => c) (fun _ => t)
  exact h.trans ⟨fun e => e.2 .unit, fun e => ⟨(built A).property,fun _ => e⟩⟩

theorem represents_iff (c : Complete Y) (t : Truncated Y) (f : target A ⟶ Y) :
    ExactCells (built A).val (transported A f) ↔ ∃ g, Inverse f g :=
  (exact_iff c t f).trans (pointwise_iff_inverse (GlobularCylinder.target (built A)).1.1 c.1 f)

theorem map_iff {B : Enrichment.Category n} (F : Enrichment.Functor A B) :
    ExactCells (built A).val (transported A (realize F)) ↔ F.DK :=
  let b := GlobularCylinder.target (built B)
  (exact_iff b.1 b.2 (realize F)).trans (criterion F)

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
