module
public import Geometry.AdmissibleEnrichment
public import WeakUnits.ExtractedWeakUnits

@[expose] public section

/-! # Every recursive boundary yields a weakly unital enrichment -/
namespace WeakUnits.Geometry.GlobularHoms
open CategoryTheory StrictProducts Cells.Native
open Cells.Native.Globular (Model Arrow)
open Enrichment
noncomputable section
variable {n : ℕ} {C : Type} {e v : ℕ} {T : Cells.Signature C e v} {L : Cells.Layer T}
    {V : Tower v L.next n} {j : e < v} (r : (Tower.step j L V).Recursive)
    (b : e+1+n ≤ v) (a : C)
theorem test_enriched (x : L.X a) (p : Vertex ((enriched r b a).hom x x).val) :
    Weak (operation (enriched r b a)) (x := x) p ↔
      Tower.UnitAt r (x := x) (Extraction.encode r b (x := x) (y := x) p) :=
  Extraction.weak_iff r b (x := x) p

theorem enriched_unital : hasWeakUnits (enriched r b a) :=
  Extraction.unital r b a

theorem recursive_unital (X : Source (n+1)) : hasWeakUnits (recursiveHoms X) := by
  obtain ⟨⟨X,r⟩⟩ := X
  cases X with
  | step j L V => exact enriched_unital r (by omega) PUnit.unit

end
end WeakUnits.Geometry.GlobularHoms
