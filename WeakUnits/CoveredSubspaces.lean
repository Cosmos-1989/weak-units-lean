module
public import WeakUnits.VertexSubspaces
public import WeakUnits.LocalizationLabels
public import WeakUnits.GlobularRecognition

@[expose] public section

/-! # The union of marked components satisfying all globular boundary tests -/

namespace WeakUnits.Rezk.Kan.Enriched.Labels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Cells Cells.Native
open Cells.Native.Recognition.Rectangular (single Covered)
noncomputable section
variable {n : Nat} (A : Globular n) {T : Pre (theta n)}

abbrev markedRect (T : Pre (theta n)) :=
  asSpace (Disks.rectDerived (A.marks .unit) T).toSimp

def forgetRect (T : Pre (theta n)) :
    Tamsamani.Hom (markedRect A T) (asSpace (Recognition.Rectangular.maps (A.nerve .unit) T)) :=
  Basis.asHom (Disks.rectDerived (A.marks .unit) T).incl

theorem forget_class {x y : (markedRect A T).pt () 0}
    (h : Tamsamani.cls (markedRect A T) x = Tamsamani.cls (markedRect A T) y) :
    (Recognition.Rectangular.maps (A.nerve .unit) T).cls x.val = (Recognition.Rectangular.maps (A.nerve .unit) T).cls y.val :=
  congrArg (Tamsamani.pcMap (forgetRect A T) ()) h

def boundary (k : Outer.CompleteSegal T) : Select.Test (markedRect A T) where
  holds z := Covered (single (T := A) (X := T) z.val)
  invariant := by
    intro x y h
    apply Recognition.Rectangular.invariant (fun _ => k)
    intro a
    cases a
    exact forget_class A h

theorem recognizes (k : Outer.CompleteSegal T) (t : Rect.Multi.Top T)
    (x : (markedRect A T).pt () 0) (h : (Select.part (boundary A k)).has x) :
    A.Recursive ∧ ∃ j : Transform (A.real .unit) T,
      Recognition.Rectangular.Compares x.val j ∧ Realization.Pointwise j ∧
      ∀ l, Recognition.Rectangular.Compares x.val l →
        ((A.real .unit).maps T).cls j.plain = ((A.real .unit).maps T).cls l.plain :=
  Recognition.Rectangular.lemma_8_1 A k t x.val ((Select.vertex (boundary A k) x).mp h)

end
end WeakUnits.Rezk.Kan.Enriched.Labels
