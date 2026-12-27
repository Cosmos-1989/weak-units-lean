module
public import WeakUnits.FourLabelRecognition

@[expose] public section

/-! # Weak units and Dwyer–Kan equivalences tested against labelled four-dimensional targets -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

namespace Rectangular
open Outer (CompleteSegal)
open Rect.Multi (Top)
open Recognition.Rectangular (Covered single maps CoherentLabel)
variable {X Y : Pre (theta 4)}

open Recognition.Rectangular (Square before after)

def Compatible (p : StrictMap U V) (g : Transform X Y) (u : Label U X) (v : Label V Y) :=
  (maps (nerve U) Y).cls ((after _ g).app u) =
  (maps (nerve U) Y).cls ((before (onNerve p) Y).app v)

variable {p : StrictMap U V} {g : Transform X Y} {u : Label U X} {v : Label V Y}

theorem Compatible.square (e : Compatible p g u v) :
    Square (strict p) (fun _ => g) (single (T := tower U) u) (single (T := tower V) v) := by
  intro a
  cases a
  exact e

variable (k : CompleteSegal X) (t : Top X) (r : Tests U u)
    (l : CompleteSegal Y) (b : Top Y) (s : Tests V v)
include k t r l b s

theorem unital_iff : StrictMap.Unital p ↔ ∃ g : Transform X Y, Compatible p g u v := by
  have h := Recognition.Rectangular.preserves_iff (m := strict p) (fun _ => l)
    (fun _ => k) (fun _ => t) (fun _ => b) r s
  rw [← FourNerve.preserves_iff (recognition k t r).1 (recognition l b s).1]
  exact h.trans ⟨fun ⟨g,e⟩ => ⟨g .unit,e .unit⟩,fun ⟨g,e⟩ => ⟨fun _ => g,e.square⟩⟩

theorem weak_iff (e : Compatible p g u v) :
    StrictMap.Weak p ↔ Realization.Pointwise g :=
  (dk_iff (recognition k t r).1 (recognition l b s).1).symm.trans
    ((Square.dk_iff (fun _ => l) (fun _ => k) (fun _ => t) (fun _ => b)
      r s e.square).trans ⟨fun h => h .unit,fun h _ => h⟩)

end Rectangular
end
end WeakUnits.Cells.Native.FourNerve
