module
public import WeakUnits.CoveragePaths
public import WeakUnits.CoherentRestriction

@[expose] public section

/-! # Reading globular coverage directly on coherent rectangular labellings

The homotopy right extension evaluates the coherent labelling at each
globe together with the coherent data on all its rectangular probes.
Its fixed-endpoint homs compute the component tests recursively.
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

abbrev row (X : Pre (theta n)) := (restrict (site n) X).pull (rho n)

abbrev maps (P : Space (site n)) (X : Pre (theta n)) :=
  Ran.derived (P.pull (rho n)) (row X)

abbrev Label (U : Tower w S n) (Y : B → Pre (theta n)) :=
  ∀ a, (maps (U.nerve a) (Y a)).obj 0

abbrev target (X : Pre (theta n)) := Ran.extend (rho n) (row X)

def read (v : Label U Y) : LabelsAt U (fun a => target (Y a)) :=
  fun a => Mor.forget ((Ran.adjunction (rho n) (U.nerve a) (row (Y a))).inv.app (v a))

def Covered (v : Label U Y) := Test U (read v)

def Same (u v : Label U Y) := ∀ a,
  (maps (U.nerve a) (Y a)).cls (u a) = (maps (U.nerve a) (Y a)).cls (v a)

def restrictLabel (q : Family U Y) : Label U Y :=
  fun a => (Ran.coherent (rho n) (U.nerve a) (restrict (site n) (Y a))).app (q a).plain

theorem read_restrict (q : Family U Y) (a) :
    (q a).seq (Ran.unit (rho n) (restrict (site n) (Y a))) = read (restrictLabel q) a :=
  congrArg Mor.forget ((Ran.adjunction (rho n) (U.nerve a) (row (Y a))).left
    ((q a).seq (Ran.unit (rho n) (restrict (site n) (Y a)))).plain).symm

theorem fibrant {X : Pre (theta n)} (k : CompleteSegal X) : Fibrant (target X) :=
  Ran.fibrant (rho n) (T := row X) (fun _ => object_kan k.fibrant.injective _)

variable (k : ∀ a, CompleteSegal (Y a))
include k

theorem invariant {u v : Label U Y} (e : Same u v) : Covered u ↔ Covered v := by
  apply PositiveFamily.component (q := read u) (p := read v) (fun a => fibrant (k a))
  intro a
  unfold read
  rw [Mor.plain_forget,Mor.plain_forget]
  exact congrArg (Ran.adjunction (rho n) (U.nerve a) (row (Y a))).inv.components (e a)

theorem strict (q : Family U Y) : Covered (restrictLabel q) ↔ Covers U q :=
  (PositiveFamily.invariant (U := U) q (read (restrictLabel q))
    (fun a => Ran.unit (rho n) (restrict (site n) (Y a))) (read_restrict q)
    (fun a => GlobeTest.good ((Forms.thetaForms n).restrict_fibrant (k a).fibrant.injective))
    (fun a => GlobeTest.good (fibrant (k a))) (fun a => Ran.density n (k a).fibrant)).symm.trans
    (PositiveFamily.restriction q)

theorem represent (v : Label U Y) : ∃ q : Family U Y, Same (restrictLabel q) v := by
  have e (a) := (Ran.rect_equiv n (U.nerve a) (k a).fibrant).onto (v a)
  refine ⟨fun a => Mor.forget (e a).choose,fun a => ?_⟩
  unfold restrictLabel
  rw [Mor.plain_forget]
  exact (e a).choose_spec

end Rectangular
end
end WeakUnits.Cells.Native.Recognition
