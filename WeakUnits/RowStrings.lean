module
public import WeakUnits.SmallCounit

@[expose] public section

/-! # The spine map of one row of a rectangular diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

variable {R : Space (lattice C)} {Z : Simp} (O : Objects R Z)
open Ran.Strict (probe address)
open Unital.Ordinal (Vtx atVertex)

open Unital.Extension (fromPoint)
open Unital.Extension.Pin (unitStep)
open Pasting (StringDiagram)

def vread (R : Space (lattice C)) (t : C.Obj) (i : Fin (a+1)) :
    Map (R.obj (a,t)) (R.obj (0,t)) :=
  act R (Arrow.pick i) (Increasing.of_hits fun i => Fin.elim0 i) (C.unit t)

def eread (R : Space (lattice C)) (t : C.Obj) (j : Fin a) :
    Map (R.obj (a,t)) (R.obj (1,t)) :=
  act R (unitStep j).val (unitStep j).property (C.unit t)

def graph (R : Space (lattice C)) (a : Nat) (t : C.Obj) : StringDiagram a where
  points := R.obj (0,t)
  edge _ := R.obj (1,t)
  src _ := vread R t (0 : Fin 2)
  dst _ := vread R t (1 : Fin 2)

theorem v_e (j : Fin a) (i : Fin 2) (z : (R.obj (a,t)).obj n) :
    (vread R t i).app ((eread R t j).app z) =
      (vread R t (Unital.Ordinal.atVertex (unitStep j).val i)).app z := by
  refine (act_comp R (u := Arrow.pick i) (Increasing.of_hits fun i => Fin.elim0 i)
    (unitStep j).property (C.unit t) (C.unit t) z).trans ?_
  exact congrArg (fun f => (act R (Arrow.pick (Unital.Ordinal.atVertex (unitStep j).val i))
    (Increasing.of_hits fun i => Fin.elim0 i) f).app z) (C.left _)

def read (R : Space (lattice C)) (a : Nat) (t : C.Obj) :
    Map (R.obj (a,t)) (graph R a t).strings where
  app z := ⟨fun i => (vread R t i).app z,fun j => (eread R t j).app z,
    fun j => v_e j 0 z,fun j => v_e j 1 z⟩
  natural u z := StringDiagram.Entry.ext (fun _ => (vread R t _).natural u z)
    (fun _ => (eread R t _).natural u z)

def Segal (R : Space (lattice C)) := ∀ a t, HEquiv (read R a t)

def overObject (t : C.Obj) : SimpIso ((extended R).obj (pt C)) (R.obj (0,t)) :=
  ((small O (b := 0) (Nat.zero_le _) C.pt).seq (O.iso C.pt)).seq (O.iso t).symm

def overArrow (t : C.Obj) : SimpIso ((extended R).obj (susp t)) (R.obj (1,t)) :=
  small O (Nat.le_refl _) _

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
