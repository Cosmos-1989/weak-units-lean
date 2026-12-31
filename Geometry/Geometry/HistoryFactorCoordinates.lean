module
public import WeakUnits.StrictOccurrenceTheorem
public import Geometry.StrictFactorOrder

@[expose] public section

/-! # The order isomorphism on flags computes cuts in any chosen strict history -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook Steps3)
open Words Orders Factorizations
noncomputable section
variable (P : Globes.Internal.Computad) (a : (Globes.cells 3 3).obj P.T)
variable {l k : Steps3 P.syntax₃}

theorem factor_coordinates (e : ¬ Globes.Internal.Old 3 P.k a) (u : Factors P a) :
    P.intrinsicCuts a u.terms (encode (theorem_3_2 P a e u).flag) := by
  unfold Globes.Internal.Computad.intrinsicCuts Globes.Internal.Computad.underlyingTerms
  rw [strip_terms]
  exact recorded (basedFactors P a u)

def coordinateList (e : ¬ Globes.Internal.Old 3 P.k a) (h : P.Runs₃ a l) (u : Factors P a) :=
  P.inHistory h (encode (theorem_3_2 P a e u).flag)

theorem coordinates (e : ¬ Globes.Internal.Old 3 P.k a) (h : P.Runs₃ a l)
    (u : Factors P a) (D : List (Fin l.length → Bool)) :
    P.readsCuts l u.terms D ↔ D = coordinateList P a e h u := by
  have c := P.history_cuts h (factor_coordinates P a e u)
  exact ⟨fun t => ((Rewriting.Syntax.orbitEvents l).equal (Rewriting.Syntax.reads_iff.mp t)
    (Rewriting.Syntax.reads_iff.mp c)).mp rfl,by rintro rfl; exact c⟩

theorem coordinates_refine (e : ¬ Globes.Internal.Old 3 P.k a) (h : P.Runs₃ a l)
    (u v : Factors P a) :
    u ≤ v ↔ (coordinateList P a e h u).Sublist (coordinateList P a e h v) :=
  (refinement P a u v).trans
    (P.cuts_refine h (P.strict_strings.mpr u.valid) (P.strict_strings.mpr v.valid)
      (P.history_cuts h (factor_coordinates P a e u))
      (P.history_cuts h (factor_coordinates P a e v)))

end
end WeakUnits.Geometry.Subdivision.StrictHistories
