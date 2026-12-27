module
public import WeakUnits.FixedAlongSquare
public import WeakUnits.CoherentNaturality

@[expose] public section

/-! # Commutativity of coherent labellings tested on any two positive representatives -/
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

abbrev after (P : Space (site n)) {X T : Pre (theta n)} (r : Transform X T) :
    Pasting.Map (maps P X) (maps P T) :=
  (Ran.into (P.pull (rho n)) ((arrow (site n) r).pull (rho n))).induce

abbrev before {P Q : Space (site n)} (l : Mor P Q) (T : Pre (theta n)) :
    Pasting.Map (maps Q T) (maps P T) :=
  (Ran.contramap (l.pull (rho n)) (row T)).induce

def Square (m : Tower.Strict f U V) (g : ∀ a, Transform (Y a) (Z (f.map a)))
    (u : Label U Y) (v : Label V Z) :=
  ∀ a, (maps (U.nerve a) (Z (f.map a))).cls ((after _ (g a)).app (u a)) =
    (maps (U.nerve a) (Z (f.map a))).cls
      ((before (m.onNerve.mor a) _).app (v (f.map a)))

def PositiveSquare (m : Tower.Strict f U V) (g : ∀ a, Transform (Y a) (Z (f.map a)))
    (q : Family U Y) (p : Family V Z) :=
  ∀ a, ((U.nerve a).maps (restrict (site n) (Z (f.map a)))).cls
      ((q a).seq (arrow (site n) (g a))).plain =
    ((U.nerve a).maps (restrict (site n) (Z (f.map a)))).cls
      ((m.onNerve.mor a).seq (p (f.map a))).plain

theorem square_iff (k : ∀ b, CompleteSegal (Z b)) (r : Same (restrictLabel q) u)
    (s : Same (restrictLabel p) v) : Square m g u v ↔ PositiveSquare m g q p := by
  have l (a) := congrArg (after (U.nerve a) (g a)).components (r a)
  have j (a) := congrArg (before (m.onNerve.mor a) (Z (f.map a))).components (s (f.map a))
  have w (a) := congrArg (fun b => (maps (U.nerve a) (Z (f.map a))).cls
    (Pasting.Map.app b (q a).plain))
    (Ran.coherent_target (rho n) (U.nerve a) (arrow (site n) (g a)))
  constructor
  · exact fun e a => (Ran.rect_equiv n _ (k (f.map a)).fibrant).one
      ((w a).trans ((l a).trans ((e a).trans (j a).symm)))
  exact fun e a => (l a).symm.trans ((w a).symm.trans
    ((congrArg (Ran.coherent (rho n) (U.nerve a) (restrict (site n) (Z (f.map a)))).components
      (e a)).trans (j a)))

end Rectangular
end
end WeakUnits.Cells.Native.Recognition
