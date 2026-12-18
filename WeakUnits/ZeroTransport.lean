module
public import WeakUnits.Prolongation

@[expose] public section

/-! # Transport along the constant row of objects -/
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

def rotate (s t : C.Obj) := (O.iso t).to.thenMap (O.iso s).inv

theorem on_zero (g : Arrow 0 0) (k : Increasing g) (f : C.hom s t) (z : (R.obj (0,t)).obj n) :
    (act R g k f).app z = (rotate O s t).app z := by
  obtain rfl := Runs.rigid k
  exact (O.iso s).one n ((O.comm f z).trans ((O.iso s).right _).symm)

theorem fix_zero (s : C.Obj) (z : (R.obj (0,s)).obj n) : (rotate O s s).app z = z :=
  (O.iso s).left z

theorem turn_zero (s t r : C.Obj) (z : (R.obj (0,r)).obj n) :
    (rotate O s t).app ((rotate O t r).app z) = (rotate O s r).app z :=
  congrArg (O.iso s).inv.app ((O.iso t).right _)

def vertex (s : C.Obj) (p : Arrow 0 b) (k : Increasing p) :
    Map (R.obj (b,t)) (R.obj (0,s)) :=
  (act R p k (C.unit t)).thenMap (rotate O s t)

theorem vertex_is (p : Arrow 0 b) (k : Increasing p) (f : C.hom s t) (z : (R.obj (b,t)).obj n) :
    (vertex O s p k).app z = (act R p k f).app z := by
  refine (on_zero O _ (Increasing.ident 0) f ((act R p k (C.unit t)).app z)).symm.trans ?_
  refine (act_comp R _ _ _ _ _).trans ?_
  exact congrArg (fun g => (act R p k g).app z) (C.right _)

theorem vertex_move (u : Arrow 0 0) (l : Increasing u) (f : C.hom s t)
    (p : Arrow 0 b) (k : Increasing p) (z : (R.obj (b,r)).obj n) :
    (act R u l f).app ((vertex O t p k).app z) = (vertex O s (u.comp p) (l.comp k)).app z := by
  obtain rfl := Runs.rigid l
  exact (on_zero O _ _ f _).trans (turn_zero O _ _ _ _)

theorem vertex_edge (p : Arrow 0 a) (k : Increasing p) (u : Arrow a b) (l : Increasing u)
    (f : C.hom t r) (z : (R.obj (b,r)).obj n) :
    (vertex O s p k).app ((act R u l f).app z) = (vertex O s (p.comp u) (k.comp l)).app z := by
  have e := (act_comp R k l (C.unit _) f z).trans (vertex_is O _ _ _ _).symm
  exact (congrArg (rotate O s t).app e).trans (turn_zero O _ _ _ _)

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
