module
public import WeakUnits.FiniteRealization
public import WeakUnits.PureMarkedComparison
public import WeakUnits.RectangularNaturality

@[expose] public section

/-! # Proposition 7.4 for the marked nerve in every finite dimension

The mapping comparisons are actual maps of simplicial sets. Their
factorization through the pure site is an equality of maps.
-/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

open Tower (Strict)
open Tower.Strict (Marked)
variable {n : Nat}
variable {X Y Z : Model n} {u : Strict (FaceMap.ident (initial n)) X.val Y.val}

open Pasting (HEquiv)
open Realization (project)
open Disks (comparison)
open PureSite (pureProject markedRows)

theorem mapping (U : Globular n) {T : Pre (theta n)} (k : Outer.CompleteSegal T) :
    let A := U.marks .unit
    Pasting.TrivialFibration (project A T) ∧ HEquiv (comparison A T) ∧
    HEquiv ((project A T).thenMap (comparison A T)) ∧
    HEquiv (pureProject A T) ∧ HEquiv (markedRows A T) ∧
    (pureProject A T).thenMap (markedRows A T) = (project A T).thenMap (comparison A T) := by
  let A := U.marks .unit
  have a : Pasting.TrivialFibration (project A T) := Realization.lifting A k
  have b := Disks.marked_rect A T k.fibrant
  exact ⟨a,b,(HEquiv.of_trivial a).comp b,PureSite.pure_mapping A T k⟩

theorem realizes (X : Model n) :
    (Rect.Multi.truncated n).contains (X.val.real .unit) ∧
    Rect.Prolong.Tables.ProductCompatible X.val.marks ∧
    (∀ T : Pre (theta n), Outer.CompleteSegal T →
      HEquiv (project (X.val.marks .unit) T) ∧ HEquiv (comparison (X.val.marks .unit) T)) ∧
    ∀ {Y : Model n} (p : Arrow X Y),
      (X.val.label .unit).seq (arrow (site n) p.send) =
        (p.read.onNerve.mor .unit).seq (Y.val.label .unit) ∧
      (Realization.Pointwise p.send ↔ p.read.DK) :=
  ⟨⟨X.val.complete _,top X⟩,X.property.products,
    fun _ k => ⟨.of_trivial (mapping X.val k).1,(mapping X.val k).2.1⟩,
    fun p => ⟨p.natural,p.criterion⟩⟩

end
end WeakUnits.Cells.Native.Globular
