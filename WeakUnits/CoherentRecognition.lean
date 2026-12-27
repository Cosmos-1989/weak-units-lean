module
public import WeakUnits.CoherentCoverage

@[expose] public section

/-! # Lemma 8.1 for coherent rectangular labels on finite towers

A vertex of the homotopy end is arbitrary. The strict representative
and its mapping property are conclusions of the theorem.
-/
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

variable {v : Label U Y} (k : ∀ a, CompleteSegal (Y a))
    (t : ∀ a, Top (Y a)) (z : Covered v)

def Induces (v : Label U Y) (j : ∀ a, Transform (U.real a) (Y a)) :=
  Same (restrictLabel (U := U) (Y := Y)
    (fun a => (U.label a).seq (arrow (site n) (j a)))) v

include k t z

theorem strictify : ∃ q : Family U Y, Same (restrictLabel q) v ∧ Recognized U q := by
  obtain ⟨q,e⟩ := represent k v
  exact ⟨q,e,recognize k t ((strict k q).mp ((invariant k e).mpr z))⟩

theorem recognition :
    U.Recursive ∧ ∃ j : ∀ a, Transform (U.real a) (Y a),
      (∀ a, Realization.Pointwise (j a)) ∧ Induces v j := by
  obtain ⟨q,r,s⟩ := strictify k t z
  have u (a) := ((s.presents k).1 a).2
  refine ⟨s.recursive,fun a => (u a).choose,fun a => (u a).choose_spec.1,?_⟩
  have e : (fun a => (U.label a).seq (arrow (site n) (u a).choose)) = q :=
    funext fun a => (u a).choose_spec.2.1
  unfold Induces
  rw [e]
  exact r

omit t z in
theorem representative_iff {q : Family U Y} (e : Same (restrictLabel q) v) :
    Covered v ↔ Covers U q :=
  (invariant k e).symm.trans (strict k q)

omit k t z in
theorem restrict_iff {q : Family U Y} {p : Family U Y} (k : ∀ a, CompleteSegal (Y a)) :
    Same (restrictLabel q) (restrictLabel p) ↔ ∀ a,
      ((U.nerve a).maps (restrict (site n) (Y a))).cls (q a).plain =
      ((U.nerve a).maps (restrict (site n) (Y a))).cls (p a).plain :=
  ⟨fun e a => (Ran.rect_equiv n _ (k a).fibrant).one (e a),fun e a =>
    congrArg (Ran.coherent (rho n) (U.nerve a) (restrict (site n) (Y a))).components (e a)⟩

end Rectangular
end
end WeakUnits.Cells.Native.Recognition
