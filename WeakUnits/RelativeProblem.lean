module
public import WeakUnits.RelativeFace

@[expose] public section

/-! # Local lifting problems under a fixed partial label and a fixed boundary -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

open Pasting.Fillers (inc Acyclic)

structure Problem (B : Part P) (T : Pre C) {K : Simp} (U : Sub K) where
  given : PartialMap U (space (full P) T)
  base : PartialMap (Pasting.full K) (space B T)
  agree : given.post (select T (top B)) = base.restr (inc U)

namespace Problem
variable (d : Problem B T U)

abbrev solutions :=
  Pasting.Fillers.space (select T (top B)) d.given d.base

theorem fixed (t : K.obj n) (h : U.has t) (s : P.obj x) (u : B.has s) :
    (d.given.val t h).val s trivial = (d.base.val t trivial).val s u :=
  Label.at_eq (Pasting.val_eq d.agree t h) s u

def start (s : P.obj x) : PartialMap U (T.obj x) :=
  ⟨fun t h => (d.given.val t h).val s trivial,fun u t h =>
    Label.at_eq (d.given.natural u t h) s trivial⟩

def rim (s : P.obj x) : PartialMap (Pasting.full K) (space (cut B s) T) where
  val t _ :=
    { val := fun _ h => (d.base.val t trivial).val _ h
      natural := fun f g h => ((d.base.val t trivial).congr _ (B.stable f h)
        (P.comp f g s).symm).trans ((d.base.val t trivial).natural f _ h) }
  natural u t _ := Label.ext fun _ h => Label.at_eq (d.base.natural u t trivial) _ h

theorem square (s : P.obj x) :
    (d.start s).post (evaluate T (cut B s)) = (d.rim s).restr (inc U) := by
  apply PartialMap.ext
  intro m t h
  exact Label.ext fun f a =>
    ((d.given.val t h).natural f s trivial).symm.trans (d.fixed t h _ a)

abbrev atSection (s : P.obj x) :=
  Pasting.Fillers.space (evaluate T (cut B s)) (d.start s) (d.rim s)

variable {d} {s : P.obj x}

def read (a : (d.atSection s).obj n) (t : K.obj m) (v : Arrow m n) :=
  a.val.app (t,v)

theorem read_nat (a : (d.atSection s).obj n) (t : K.obj m) (v : Arrow m n)
    (u : Arrow k m) :
    read a (K.act u t) (u.comp v) = (T.obj x).act u (read a t v) :=
  a.val.natural u (t,v)

theorem read_old (a : (d.atSection s).obj n) (t : K.obj m) (v : Arrow m n)
    (f : C.hom y x) (h : B.has (P.res f s)) :
    (T.act f).app (read a t v) = (d.base.val t trivial).val _ h :=
  Label.at_eq (a.property t v).2 f h

theorem read_given (a : (d.atSection s).obj n) (t : K.obj m) (v : Arrow m n)
    (h : U.has t) :
    read a t v = (d.given.val t h).val s trivial := (a.property t v).1 h

theorem read_change (a : (d.atSection s).obj n) (u : Arrow k n)
    (t : K.obj m) (v : Arrow m k) :
    read ((d.atSection s).act u a) t v = read a t (v.comp u) := rfl

end Problem

end WeakUnits.Theta.Attachment
