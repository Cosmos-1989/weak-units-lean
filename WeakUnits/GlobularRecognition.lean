module
public import WeakUnits.InducedUniqueness

@[expose] public section

/-! # Recognition and uniqueness for one finite-dimensional nonunital globular category -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

open Labels.Joint (individual Dense)
open Rect.Multi (Top)
variable {U : Tower w S n} {Y : B → Pre (theta n)}

namespace Rectangular
open Rect (rho)
open PositiveFamily (LabelsAt Test)

variable {T : Globular n} {X : Pre (theta n)}

abbrev CoherentLabel (T : Globular n) (X : Pre (theta n)) := (maps (T.nerve .unit) X).obj 0

abbrev single (u : CoherentLabel T X) : Label T (fun _ => X) :=
  fun a => by cases a; exact u

def Compares (u : CoherentLabel T X) (j : Transform (T.real .unit) X) :=
  (maps (T.nerve .unit) X).cls
    ((Ran.coherent (rho n) (T.nerve .unit) (restrict (site n) X)).app
      ((T.label .unit).seq (arrow (site n) j)).plain) = (maps (T.nerve .unit) X).cls u

abbrev globalMap (j : Transform (T.real .unit) X) (a : PUnit) : Transform (T.real a) X :=
  by cases a; exact j

theorem Compares.family {u : CoherentLabel T X} {j : Transform (T.real .unit) X}
    (e : Compares u j) : Induces (single u) (globalMap j) := by
  intro a
  cases a
  exact e

theorem lemma_8_1 (T : Globular n) {X : Pre (theta n)} (k : CompleteSegal X)
    (t : Top X) (u : CoherentLabel T X) (s : Covered (single u)) :
    T.Recursive ∧ ∃ j : Transform (T.real .unit) X, Compares u j ∧
      Realization.Pointwise j ∧ ∀ l, Compares u l →
        ((T.real .unit).maps X).cls j.plain = ((T.real .unit).maps X).cls l.plain := by
  obtain ⟨r,v,e,g⟩ := recognition (fun _ => k) (fun _ => t) s
  exact ⟨r,v .unit,g .unit,e .unit,fun _ b => Induces.unique (fun _ => k) g b.family .unit⟩

end Rectangular
end
end WeakUnits.Cells.Native.Recognition
