module
public import WeakUnits.RectangularSquares

@[expose] public section

/-! # Coherently commuting comparisons preserve all units and induce natural equivalences -/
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

variable (l : ∀ b, CompleteSegal (Z b)) (e : Square m g u v)
include l

theorem PositiveSquare.marked (s : PositiveSquare m g q p)
    (r : Recognized U q) (d : Recognized V p) : m.Marked := by
  intro a i t h
  apply (d.marks _ i _).mpr
  exact Fixed.square (pair n i) (l _) m.onNerve (g a) (s a) ((r.marks a i t).mp h)


omit l in
theorem commute_class {P Q : Space (site n)} {M : Marking (globes n) P}
    {N : Marking (globes n) Q} {X T : Pre (theta n)}
    (k : CompleteSegal T) (p : Marking.Hom M N) (g : Transform X T)
    (j : Transform (Realization.realize M) X) (b : Transform (Realization.realize N) T)
    (h : (P.maps (restrict (site n) T)).cls
      (((Realization.insert M).seq (arrow (site n) j)).seq (arrow (site n) g)).plain =
     (P.maps (restrict (site n) T)).cls
      (p.map.seq ((Realization.insert N).seq (arrow (site n) b))).plain) :
    ((Realization.realize M).maps T).cls (j.thenMap g).plain =
    ((Realization.realize M).maps T).cls ((Realization.send p).thenMap b).plain := by
  apply faithful _ k
  exact h.trans (congrArg (fun d : Mor P (restrict (site n) (Realization.realize N)) =>
    (P.maps (restrict (site n) T)).cls (d.seq (arrow (site n) b)).plain)
    (Realization.natural p).symm)

include e

theorem Square.natural (c : m.Marked) {j : ∀ a, Transform (U.real a) (Y a)}
    {b : ∀ a, Transform (V.real a) (Z a)} (r : Induces u j) (s : Induces v b) (a) :
    ((U.real a).maps (Z (f.map a))).cls ((j a).thenMap (g a)).plain =
    ((U.real a).maps (Z (f.map a))).cls
      ((Tower.Strict.Marked.action c a).thenMap (b (f.map a))).plain :=
  commute_class (l _) (Labels.arrowAt c a) (g a) (j a) (b (f.map a))
    ((square_iff l r s).mp e a)

variable (k : ∀ a, CompleteSegal (Y a))
    (t : ∀ a, Top (Y a)) (w' : ∀ b, Top (Z b)) (r : Covered u) (s : Covered v)

include k t w' r s

theorem Square.marked : m.Marked := by
  obtain ⟨q,a,d⟩ := strictify k t r
  obtain ⟨p,b,h⟩ := strictify l w' s
  exact PositiveSquare.marked l ((square_iff l a b).mp e) d h

theorem Square.preserves :
    m.Preserves (recognition k t r).1 (recognition l w' s).1 :=
  (Tower.Strict.preserves_iff _ _ m).mpr (Square.marked l e k t w' r s)

end Rectangular
end
end WeakUnits.Cells.Native.Recognition
