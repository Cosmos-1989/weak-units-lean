module
public import WeakUnits.ZeroTransport

@[expose] public section

/-! # Evaluation at a rectangular arrow of outer degree at most one -/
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

theorem unit_outer (p : Hom (block 1 s) (block 1 t)) (h : Increasing p.outer) :
    p.outer = Arrow.ident 1 := Runs.rigid h

def arrowAt (p : Hom (block 1 s) (block 1 t)) (h : Increasing p.outer) : C.hom s t :=
  p.inner (0 : Fin 1) (0 : Fin 1) (by erw [unit_outer p h]; exact self _)

theorem determined (p : Hom (block 1 s) (block 1 t)) (h : Increasing p.outer) :
    p = uniform (Arrow.ident 1) (arrowAt p h) := by
  refine Hom.ext (unit_outer p h) ?_
  intro i j e _
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem at_uniform (g : C.hom s t) :
    arrowAt (uniform (Arrow.ident 1) g) (Increasing.ident _) = g := rfl

def low (l : b ≤ 1) (p : Hom (block a s) (block b t)) (h : Increasing p.outer) :
    Map (R.obj (b,t)) (R.obj (a,s)) := by
  have v : a ≤ b := Runs.size h
  cases a with
  | zero => exact vertex O s p.outer h
  | succ a =>
    cases a with
    | succ a => omega
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        cases b with
        | zero => exact act R (Arrow.ident _) (Increasing.ident _) (arrowAt p h)
        | succ b => omega

theorem on_uniform (l : b ≤ 1) (u : Arrow a b) (h : Increasing u)
    (f : C.hom s t) (z : (R.obj (b,t)).obj n) :
    (low O l (uniform u f) h).app z = (act R u h f).app z := by
  have e := Runs.size h
  cases a with
  | zero => exact vertex_is O u h f z
  | succ a =>
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 1 := by omega
    obtain rfl := Runs.rigid h
    rfl

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
