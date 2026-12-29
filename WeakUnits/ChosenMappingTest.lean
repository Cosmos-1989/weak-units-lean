module
public import WeakUnits.ChosenMarks

@[expose] public section

/-! # The localization test on simplicial strings of chosen replacements -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

variable (R : Choice n) {Z : Tamsamani.Space.{1} 1}

abbrev pre (Z : Tamsamani.Space.{1} 1) :=
  (MG.restriction (identities n) Z).comp (pull R Z)

theorem localized (h : CSS.Complete Z) : Invertible (pre R Z) :=
  (MG.relative (identities n) h).invertible.comp (marked_mapping R h.fibrant)

theorem lands (Z : Tamsamani.Space.{1} 1) :
    Lands (MG.selected (dk R) Z) (Rezk.Kan.restrict (display R) Z) :=
  (Closed.iff (MG.selected_closed (dk R) Z) ((commutes R).before Z).zero).mp
    (MG.into _ (dk R) Z (fun x e => (inverts R x e).map (ordinaryAction (n := n))))

abbrev test (Z : Tamsamani.Space.{1} 1) := MG.markedPre (lands R Z)

theorem square (Z : Tamsamani.Space.{1} 1) : Homotopic
    ((Rezk.Kan.restrict (ordinaryAction (n := n)) Z).comp (pre R Z)) (test R Z) :=
  Closed.reflect (MG.selected_closed _ _) ((commutes R).before Z).zero

theorem universal (c : Invertible (CSS.induced (realization n))) (h : CSS.Complete Z) :
    Invertible (test R Z) :=
  (((Enriched.lift_equiv (Theory.truncated n) h.fibrant).comp
    (CSS.into_complete c h)).comp (localized R h)).replace (square R Z)

theorem characterization :
    (∀ {Z : Tamsamani.Space.{1} 1}, CSS.Complete Z → Invertible (test R Z)) ↔
    Invertible (CSS.induced (realization n)) := by
  refine ⟨?_,fun k _ h => universal R k h⟩
  intro k
  apply (CSS.comparison_criterion _).mpr
  intro Z h
  exact (Enriched.lift_equiv (Theory.truncated n) h.fibrant).cancel_left
    ((localized R h).cancel_right ((k h).replace (square R Z).symm))

theorem recursive_universal (h : CSS.Complete Z) :
    Invertible (test (recursiveChoice 4) Z) :=
  universal _ complete_theta h

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
