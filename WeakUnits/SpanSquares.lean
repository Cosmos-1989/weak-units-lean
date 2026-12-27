module
public import WeakUnits.SpanRecognition
public import WeakUnits.CoherentUnitPreservation

@[expose] public section

/-! # A map of spans gives the coherent square required for functorial recognition -/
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

namespace Span
variable {D : Span U Y} {E : Span V Z}

structure Morphism (m : Tower.Strict f U V) (g : ∀ a, Transform (Y a) (Z (f.map a)))
    (D : Span U Y) (E : Span V Z) where
  map : ∀ a, Mor (D.apex a) (E.apex (f.map a))
  left : ∀ a, (map a).seq (E.left (f.map a)) =
    (D.left a).seq ((m.onNerve.mor a).pull (rho n))
  right : ∀ a, (map a).seq (E.right (f.map a)) =
    (D.right a).seq ((arrow (site n) (g a)).pull (rho n))

theorem post {L : Space (Rect.axes n)} {X T : Pre (theta n)}
    (p : Mor L (row X)) (b : Transform X T) :
    (Ran.into L ((arrow (site n) b).pull (rho n))).induce.app
        ((Ran.asDerived _ _).app p.plain) =
    (Ran.asDerived _ _).app (p.seq ((arrow (site n) b).pull (rho n))).plain :=
  congrArg (fun r => Pasting.Map.app r p.plain)
    (Ran.coherent_target (Ran.identical (Rect.axes n)) L ((arrow (site n) b).pull (rho n))).symm

variable (l : ∀ b, CompleteSegal (Z b)) (s : Morphism m g D E)
include l s

theorem Morphism.square (r : D.Represents u) (t : E.Represents v) :
    Square m g u v := by
  intro a
  let d := (Ran.into (D.apex a) ((arrow (site n) (g a)).pull (rho n))).induce
  let b := (Ran.contramap (s.map a) (row (Z (f.map a)))).induce
  apply (Ran.pre_equiv (R := row (Z (f.map a))) (D.weak a)
    (fun _ => object_kan (l (f.map a)).fibrant.injective _)).one
  refine (congrArg d.components (r a)).trans ?_
  have h := congrArg b.components (t (f.map a))
  unfold pullback incoming at h
  change (Ran.derived (D.apex a) (row (Z (f.map a)))).cls
    (d.app (D.incoming a)) = _
  unfold incoming d
  rw [post,← s.right]
  refine h.symm.trans ?_
  exact congrArg (fun p => (Ran.derived (D.apex a) (row (Z (f.map a)))).cls
    ((Ran.contramap p (row (Z (f.map a)))).induce.app (v (f.map a)))) (s.left a)

variable (k : ∀ a, CompleteSegal (Y a))
include k

theorem Morphism.natural (c : m.Marked) {j : ∀ a, Transform (U.real a) (Y a)}
    {b : ∀ a, Transform (V.real a) (Z a)} (r : D.Factors j) (t : E.Factors b) (a) :
    ((U.real a).maps (Z (f.map a))).cls ((j a).thenMap (g a)).plain =
    ((U.real a).maps (Z (f.map a))).cls
      ((Tower.Strict.Marked.action c a).thenMap (b (f.map a))).plain :=
  Square.natural l (Morphism.square l s (D.labels k) (E.labels l)) c
    ((factors k).mp r) ((factors l).mp t) a

theorem Morphism.preserves (t : ∀ a, Top (Y a)) (w' : ∀ b, Top (Z b))
    (r : Covered (D.label k)) (p : Covered (E.label l)) :
    m.Preserves (recognize k t r).1 (recognize l w' p).1 :=
  Square.preserves l (Morphism.square l s (D.labels k) (E.labels l)) k t w' r p

end Span
end Rectangular
end
end WeakUnits.Cells.Native.Recognition
