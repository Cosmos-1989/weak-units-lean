module
public import WeakUnits.RepresentableRows
public import WeakUnits.ProbeFibration

@[expose] public section

/-! # Evaluation at an outer ordinal preserves injective fibrancy -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
open Rect
open Bar (Bifunctor)
open Pasting (SimpIso)
variable {A B G H : Space (inj W)} {Y T : Space (inj V)}

namespace Free
open Pasting (discrete)
variable {i j : Nat}

def run (A : Space (inj W)) (x : C.Obj) (u : ord.Hom j i) :
    Map (A.obj (i,x)) (A.obj (j,x)) :=
  A.act (x := (j,x)) (y := (i,x)) (u.val,C.unit x) ⟨u.property,W.unit _⟩

theorem change (A : Space (inj W)) (f : C.hom x y) (h : W.has f)
    (a : ord.Hom k j) (u : ord.Hom j i) (z : (A.obj (i,y)).obj n) :
    (run A x (ord.mul a u)).app (((level A i).act f h).app z) =
      (A.act (x := (k,x)) (y := (j,y)) (a.val,f) ⟨a.property,h⟩).app ((run A y u).app z) := by
  refine (A.comp (x := (k,x)) (y := (i,x)) (z := (i,y)) ((ord.mul a u).val,C.unit x)
    (Arrow.ident i,f) ⟨(ord.mul a u).property,W.unit x⟩ ⟨Increasing.ident _,h⟩ z).trans ?_
  refine Eq.trans ?_ (A.comp (x := (k,x)) (y := (j,y)) (z := (i,y)) (a.val,f) (u.val,C.unit y)
    ⟨a.property,h⟩ ⟨u.property,W.unit _⟩ z).symm
  apply Probes.action_eq
  exact Prod.ext rfl ((C.left f).trans (C.right f).symm)

def expand (g : Mor P (level A i)) : Mor (obj i P) A where
  val x :=
    { app := fun t => (run A x.2 t.1).app ((g.val x.2).app t.2)
      natural := fun u t => (congrArg (run A x.2 t.1).app ((g.val x.2).natural u t.2)).trans
        ((run A x.2 t.1).natural u _) }
  natural f h t :=
    (congrArg (run A _ _).app (g.natural f.2 h.2 t.2)).trans
      (change A f.2 h.2 ⟨f.1,h.1⟩ t.1 _)

def reduce (d : Mor (obj i P) A) : Mor P (level A i) where
  val x :=
    ⟨fun s => (d.val (i,x)).app (ord.one i,s),fun u s => (d.val (i,x)).natural u (ord.one i,s)⟩
  natural := by
    intro x y n f h t
    exact d.natural (x := (i,x)) (y := (i,y)) (Arrow.ident i,f)
      ⟨Increasing.ident i,h⟩ (ord.one i,t)

theorem fibrant (k : Fibrant A) (i : Nat) : Fibrant (level A i) := by
  intro P Q f u v g
  obtain ⟨d,l⟩ := k (map i f) (mono i u) (fun x => vertical _ (v x.2)) (expand g)
  refine ⟨reduce d,Mor.ext fun x n t => ?_⟩
  exact (congrArg (fun p : Mor (obj i P) A => (p.val (i,x)).app (ord.one i,t)) l).trans
    (A.ident ((g.val x).app t))

end Free

end Row
end Positive
end WeakUnits.Theta
