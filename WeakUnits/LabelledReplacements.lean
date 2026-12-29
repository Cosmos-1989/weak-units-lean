module
public import WeakUnits.LayerRealization
public import WeakUnits.SquareComposition

@[expose] public section

/-! # Fibrant models carrying a trivial cofibration from the marked realization -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
open Pasting (HEquiv Simp Map TrivialFibration simplex discrete)
open Rect.Multi (truncated)
noncomputable section
variable {n m k : Nat} {A B D : Model n}

abbrev Display (A : Model n) := Tower.Presentation A.val .unit
abbrev recursive (A : Model n) : Display A := A.property.present .unit

structure Replacement (A : Model n) where
  obj : Pre (theta n)
  complete : CompleteSegal obj
  inc : Transform (A.val.real .unit) obj
  monic : SmallObject.Mono inc
  weak : Pointwise inc

namespace Replacement

def canonical (A : Model n) : Replacement A :=
  ⟨_,A.val.complete .unit,Transform.id _,fun _ _ _ _ e => e,
    fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩⟩

variable (X : Replacement A)

def comparison : Comparisons.Object (theta n) :=
  ⟨_,_,X.inc,X.monic,X.weak,(A.val.complete .unit).fibrant.injective,
    X.complete.fibrant.injective⟩

def label := (A.val.label .unit).seq (arrow (site n) X.inc)

theorem valid : ((A.val.marks .unit).valid X.obj).has X.label.plain :=
  ((Realization.project _ X.obj).app X.inc.plain).property

theorem presents : Realization.Presents (A.val.marks .unit) X.label X.valid :=
  (Realization.pointwise_iff _ X.complete X.valid (p := X.inc) rfl).mp X.weak

def display : Display A := ⟨X.obj,X.complete,X.label,X.valid,X.presents⟩

theorem truncated_obj : (truncated n).contains X.obj :=
  (truncated n).stable ⟨A.val.complete .unit,top A⟩ X.complete X.inc X.weak

theorem restricts {T : Pre (theta n)} (h : CompleteSegal T) :
    TrivialFibration (Realization.test (A.val.marks .unit) X.label X.valid T) :=
  Pasting.TrivialFibration.seq (Comparisons.restriction X.comparison h.fibrant.injective)
    (Realization.lifting (A.val.marks .unit) h)

end Replacement

end
end WeakUnits.Cells.Native.Globular
