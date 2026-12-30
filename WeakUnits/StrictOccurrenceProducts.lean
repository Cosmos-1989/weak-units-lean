module
public import WeakUnits.StrictAxisTranslation
public import WeakUnits.RegisteredProduct

@[expose] public section

/-! # Disjoint event orders and coherent reindexing under internal composition -/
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

def Product (P : Internal.Computad) : Axis →
    (cells 3 3).obj P.T → (cells 3 3).obj P.T → (cells 3 3).obj P.T → Prop
  | .horizontal => axis₀ 2 P.T
  | .vertical => axis₁ 1 P.T

theorem computation (h : P.Product d a b c) :
    d.Fits (P.top a).val.src (P.top b).val.src ∧
    d.lower (P.top a).val (P.top b).val = (P.top c).val := by
  cases d
  · exact ⟨trivial,P.row h⟩
  · exact P.column h

def occurrenceMap (h : P.Product d a b c) :
    E (P.top a) ⊕ E (P.top b) → E (P.top c) :=
  indexAt (combined (P.computation h).1) _ (P.computation h).2

theorem lemma_3_3 (h : P.Product d a b c) :
    Register.ProductOrder (P.computation h).1 (P.top c).val (P.occurrenceMap h) :=
  Register.product_order (P.computation h).1 (P.computation h).2

/-- Any prior, independently chosen assembly of each input gives
the same occurrence map on the output. -/
theorem product_coherence (h : P.Product d a b c)
    {X Y : Assembly P.syntax₃} (l : X.arrow = (P.top a).val) (r : Y.arrow = (P.top b).val)
    (e : Assembly.Fits d X Y) :
    indexAt (Assembly.join d X Y e) (P.top c).val
        ((congr (congrArg d.lower l) r).trans (P.computation h).2) =
      P.occurrenceMap h ∘ Sum.map (indexAt X _ l) (indexAt Y _ r) :=
  (Register.changes _ _ _).coherent
    ((Assembly.Change.under d e (z := display (P.top a).val) (t := display (P.top b).val)
      (P.computation h).1 (Register.changes X _ l) (Register.changes Y _ r)).thenDo
        (P.lemma_3_3 h).changes)

end
end WeakUnits.StrictTower.Globes.Internal.Computad
