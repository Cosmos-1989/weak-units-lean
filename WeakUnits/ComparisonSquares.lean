module
public import WeakUnits.CoherentUnitPreservation
public import WeakUnits.RecognitionConverse

@[expose] public section

/-! # Coherent commutativity is equivalent to commutativity after realization -/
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

variable {C : Type} {S' : Signature C d w} {V : Tower w S' n} {Z : C → Pre (theta n)}
    {f : FaceMap S S'} {q : Family U Y} {p : Family V Z}
    {u : Label U Y} {v : Label V Z}
    {m : Tower.Strict f U V} {g : ∀ a, Transform (Y a) (Z (f.map a))}

variable {j : ∀ a, Transform (U.real a) (Y a)}
    {b : ∀ a, Transform (V.real a) (Z a)}
    (r : Induces u j) (s : Induces v b) (l : ∀ a, CompleteSegal (Z a))

theorem on_label {P : Space (site n)} (A : Marking (globes n) P)
    {T : Pre (theta n)} {p q : Transform (Realization.realize A) T}
    (e : ((Realization.realize A).maps T).cls p.plain =
        ((Realization.realize A).maps T).cls q.plain) :
    (P.maps (restrict (site n) T)).cls ((Realization.insert A).seq (arrow (site n) p)).plain =
    (P.maps (restrict (site n) T)).cls ((Realization.insert A).seq (arrow (site n) q)).plain :=
  let w : Pasting.Map (A.valid T).toSimp (P.maps (restrict (site n) T)) :=
    ⟨fun x => x.val,fun _ _ => rfl⟩
  congrArg ((Realization.project A T).thenMap w).components e

theorem restrict_class {P Q : Space (site n)} {M : Marking (globes n) P}
    {N : Marking (globes n) Q} {X T : Pre (theta n)}
    (p : Marking.Hom M N) (g : Transform X T)
    (j : Transform (Realization.realize M) X) (b : Transform (Realization.realize N) T)
    (h : ((Realization.realize M).maps T).cls (j.thenMap g).plain =
      ((Realization.realize M).maps T).cls ((Realization.send p).thenMap b).plain) :
    (P.maps (restrict (site n) T)).cls
      (((Realization.insert M).seq (arrow (site n) j)).seq (arrow (site n) g)).plain =
     (P.maps (restrict (site n) T)).cls
      (p.map.seq ((Realization.insert N).seq (arrow (site n) b))).plain :=
  (on_label M h).trans (congrArg (fun d : Mor P (restrict (site n) (Realization.realize N)) =>
    (P.maps (restrict (site n) T)).cls (d.seq (arrow (site n) b)).plain)
    (Realization.natural p))

def RealSquare (c : m.Marked)
    (j : ∀ a, Transform (U.real a) (Y a)) (b : ∀ a, Transform (V.real a) (Z a))
    (g : ∀ a, Transform (Y a) (Z (f.map a))) :=
  ∀ a, ((U.real a).maps (Z (f.map a))).cls ((j a).thenMap (g a)).plain =
    ((U.real a).maps (Z (f.map a))).cls
      ((Tower.Strict.Marked.action c a).thenMap (b (f.map a))).plain

include r s l in
theorem natural_iff (c : m.Marked) : Square m g u v ↔ RealSquare c j b g := by
  refine ⟨fun e => Square.natural l e c r s,fun e => (square_iff l r s).mpr ?_⟩
  intro a
  exact restrict_class (Labels.arrowAt c a) (g a) (j a) (b (f.map a)) (e a)

end Rectangular
end
end WeakUnits.Cells.Native.Recognition
