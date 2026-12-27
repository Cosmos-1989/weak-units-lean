module
public import WeakUnits.AdjacentLabels

@[expose] public section

/-! # Equivalence of the consecutive-edge comparison with a family of lifting conditions -/

namespace WeakUnits.Theta.Positive.Rect
open Site SmallObject Entire
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
open Prolong.Full (rows Regular)
open Prolong (Segal graph read)
noncomputable section
variable {C : Cat} {a b m n : Nat} {Y : Pre (delta C)}
namespace Tests

open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
namespace Spine

variable {t : C.Obj}
def collect (Y : Pre (delta C)) (a : Nat) (t : C.Obj) :
    Map (space (part a t) Y) (graph (rows Y) a t).strings :=
  ⟨extract,fun _ _ => rfl⟩

def spineIso (Y : Pre (delta C)) (a : Nat) (t : C.Obj) :
    SimpIso ((part a t).asPre.const.maps Y) (graph (rows Y) a t).strings :=
  (Attachment.labels (part a t) Y).seq
    { to := collect Y a t
      inv :=
        { app := label
          natural := by
            intro k l u z
            have one : Function.Injective (@(collect Y a t).app k) := fun {p q} h =>
              (label_extract p).symm.trans ((congrArg label h).trans (label_extract q))
            exact one ((extract_label _).trans (((collect Y a t).natural u (label z)).trans
              (congrArg ((graph (rows Y) a t).strings.act u) (extract_label z))).symm) }
      left := label_extract
      right := extract_label }

def inclusion (a : Nat) (t : C.Obj) := (part a t).embed.const

theorem mono (a : Nat) (t : C.Obj) : Mono (inclusion a t) :=
  fun _ _ _ _ e => Subtype.ext e

theorem square (Y : Pre (delta C)) (a : Nat) (t : C.Obj) :
    ((inclusion a t).into Y).thenMap (spineIso Y a t).to =
      (yoneda (C := delta C) (a,t) Y).to.thenMap (read (rows Y) a t) := by
  apply Map.ext
  intro n q
  have h (p : Piece a) :
      (q.val (p.len,t)).app (m := n) (probe t p,Arrow.ident n) =
      (Y.act (x := (p.len,t)) (y := (a,t)) (probe t p)).app
        ((q.val (a,t)).app (m := n) ((delta C).unit (a,t),Arrow.ident n)) :=
    (congrArg (fun g => (q.val (p.len,t)).app (m := n) (g,Arrow.ident n))
      ((delta C).right (probe t p)).symm).trans
      (q.natural (x := (p.len,t)) (y := (a,t)) (probe t p) ((delta C).unit (a,t),Arrow.ident n))
  exact Pasting.StringDiagram.Entry.ext (fun i => h (.vertex i)) (fun j => h (.edge j))

theorem restriction (k : InjectiveFibrant Y) (a : Nat) (t : C.Obj) :
    TrivialFibration ((inclusion a t).into Y) ↔ HEquiv (read (rows Y) a t) := by
  rw [Pasting.KanFibration.trivial_iff (Entire.kan (mono a t) k)]
  have e := HEquiv.of_iso (yoneda (C := delta C) (a,t) Y)
  have v := HEquiv.of_iso (spineIso Y a t)
  constructor
  · intro h
    apply HEquiv.cancel_left e
    rw [← square]
    exact h.comp v
  intro h
  apply HEquiv.cancel_right v
  rw [square]
  exact e.comp h

def test (a : Nat) (t : C.Obj) := Frame.generator (inclusion a t)

theorem valid (k : InjectiveFibrant Y) (l : Segal (rows Y)) (a : Nat) (t : C.Obj) (m : Nat) :
    TrivialFibration ((test a t m).inc.into Y) :=
  Frame.valid _ (mono _ _) k ((restriction k _ _).mpr (l a t)) m

theorem criterion (k : InjectiveFibrant Y) (l : ∀ a (t : C.Obj) m, Extends (test a t m).inc Y) :
    Segal (rows Y) :=
  fun a t => (restriction k a t).mp (Frame.criterion _ (mono _ _) (l a t))

end Spine
end Tests
end
end WeakUnits.Theta.Positive.Rect
