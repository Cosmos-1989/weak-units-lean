module
public import WeakUnits.AdjacentOverlap

@[expose] public section

/-! # Extension of compatible consecutive edges over the whole horizontal spine -/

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

variable {s t r : C.Obj} {x y : (delta C).Obj}
abbrev Labels (Y : Pre (delta C)) (a : Nat) (t : C.Obj) (n : Nat) :=
  Label (part a t) (Y.level n)

def assign (z : StringAt Y a t n) (w : (delta C).hom x (a,t))
    (h : (part a t).has (x := x) w) : (Y.obj x).obj n :=
  value z h.choose h.choose_spec.choose w.2

theorem assignment (z : StringAt Y a t n) (w : (delta C).hom x (a,t))
    (h : (part a t).has (x := x) w) {p : Piece a} {u : Arrow x.1 p.len}
    (e : u.comp p.code = w.1) : assign z w h = value z p u w.2 :=
  agree z _ _ w.2 (h.choose_spec.choose_spec.trans e.symm)

def label (z : StringAt Y a t n) : Labels Y a t n where
  val := assign z
  natural := by
    intro x y f w h
    obtain ⟨p,u,e⟩ := h
    have l : u.comp p.code = w.1 := e
    have k : (f.1.comp u).comp p.code = ((delta C).mul f w).1 :=
      congrArg (fun v => f.1.comp v) l
    exact (assignment z ((delta C).mul f w) _ k).trans
      ((Y.comp (x := x) (y := y) (z := (p.len,t)) f (u,w.2) (readPiece z p)).symm.trans
        (congrArg (Y.act f).app (assignment z w _ l).symm))

def unpack (q : Labels Y a t n) (p : Piece a) : (Y.obj (p.len,t)).obj n :=
  q.val (probe t p) (membership t p)

theorem unpack_label (z : StringAt Y a t n) (p : Piece a) : unpack (label z) p = readPiece z p :=
  (assignment z (x := (p.len,t)) (probe t p) _ (p := p) (u := Arrow.ident _) rfl).trans
    (Y.ident (x := (p.len,t)) _)

theorem recover (q : Labels Y a t n) (w : (delta C).hom x (a,t))
    (h : (part a t).has (x := x) w) {p : Piece a} {u : Arrow x.1 p.len}
    (e : u.comp p.code = w.1) :
    q.val w h = (Y.act (x := x) (y := (p.len,t)) (u,w.2)).app (unpack q p) := by
  have l : (delta C).mul (x := x) (y := (p.len,t)) (z := (a,t))
      (u,w.2) (probe t p) = w := Prod.ext e (C.right w.2)
  refine Eq.trans ?_ (q.natural (x := x) (y := (p.len,t)) (u,w.2) (probe t p) (membership t p))
  exact (show ∀ v : (delta C).hom x (a,t), ∀ hv : (part a t).has (x := x) v,
      v = w → q.val w h = q.val v hv from fun _ _ h => by cases h; rfl) _ _ l

def extract (q : Labels Y a t n) : StringAt Y a t n where
  vertex i := unpack q (.vertex i)
  column j := unpack q (.edge j)
  left j := (recover q (x := (0,t)) (probe t (.vertex j.castSucc)) (membership _ _)
    (p := .edge j) (u := Arrow.pick (0 : Fin 2)) rfl).symm
  right j := (recover q (x := (0,t)) (probe t (.vertex j.succ)) (membership _ _)
    (p := .edge j) (u := Arrow.pick (1 : Fin 2)) rfl).symm

theorem read_extract (q : Labels Y a t n) (p : Piece a) :
    readPiece (extract q) p = unpack q p := by cases p <;> rfl

theorem label_extract (q : Labels Y a t n) : label (extract q) = q := by
  apply Label.ext
  intro x w h
  obtain ⟨p,u,e⟩ := h
  refine (assignment (extract q) (x := x) w _ (p := p) (u := u) e).trans ?_
  unfold value
  rw [read_extract]
  exact (recover q (x := x) w _ (p := p) (u := u) e).symm

theorem extract_label (z : StringAt Y a t n) : extract (label z) = z :=
  Pasting.StringDiagram.Entry.ext (fun i => unpack_label z (.vertex i))
    (fun j => unpack_label z (.edge j))

end Spine
end Tests
end
end WeakUnits.Theta.Positive.Rect
