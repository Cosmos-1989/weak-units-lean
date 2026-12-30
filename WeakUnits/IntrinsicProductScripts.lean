module
public import WeakUnits.ScriptChanges
public import WeakUnits.StrictOccurrenceProducts

@[expose] public section

/-! # The two written inputs and the intrinsic map of occurrences -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Theta.Strings Theta.Collapse.Wreath
open Rewriting (Axis)
variable {a b c : (cells 3 3).obj P.T}

open Rewriting.Marked
open Register (combined display indexAt)
variable {d : Axis}
open Rewriting.Syntax

/-- Either direction of composition in the strict source gives the
unique map readable by context squares on its packed history. -/
theorem occurrence_by_squares (h : P.Product d a b c)
    (s : Script P.syntax₃ (E (P.top a) ⊕ E (P.top b)))
    (u : Packed d (P.top b).val.src (P.top a).val.dst
      (Register.history (P.top a).val) (Register.history (P.top b).val) s)
    (f : E (P.top a) ⊕ E (P.top b) → E (P.top c)) :
    Renames f s (Register.history (P.top c).val) ↔ f = P.occurrenceMap h := by
  let m := (P.computation h).1
  rw [(packed_join (display (P.top a).val) (display (P.top b).val) m s).mp u]
  exact names_iff (U := combined m) (P.top c).val (P.computation h).2 f

theorem reassemble_by_squares (h : P.Product d a b c)
    {X Y : Assembly P.syntax₃} (l : X.arrow = (P.top a).val) (r : Y.arrow = (P.top b).val)
    (e : Assembly.Fits d X Y) {s} (v : Packed d Y.arrow.src X.arrow.dst X.record Y.record s)
    (f : X.Event ⊕ Y.Event → E (P.top c)) :
    Renames f s (Register.history (P.top c).val) ↔
      f = P.occurrenceMap h ∘ Sum.map (indexAt X _ l) (indexAt Y _ r) := by
  rw [(packed_join X Y e s).mp v,← P.product_coherence h l r e]
  exact names_iff (U := Assembly.join d X Y e) (P.top c).val
    ((congr (congrArg d.lower l) r).trans (P.computation h).2) f

end
end WeakUnits.StrictTower.Globes.Internal.Computad
