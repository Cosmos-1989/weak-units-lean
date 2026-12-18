module
public import WeakUnits.ShortRows

@[expose] public section

/-! # Preserving the object and arrow labels under row replacement -/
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

open Unital.Extension.Pin (Inner inner family)
open Outer (CompleteSegal)
open Pasting (discrete)
open Row (level)
variable {R : Space (lattice C)} {I : Type} (B : Objects R (discrete I))

namespace Rows
open Pasting (Sub)
open Pasting.ComponentsOf (Closed cut)
open Unital.Extension (node)
open Unital.Extension.Pin
variable {u v w : I}

open Row (boxes)

variable {P : Space W.step}

variable (a : ArrowData P R) (o : Map (P.obj (pt C)) (discrete I)) (l : Aligned B a o)

def pair : Short.Pair P (smaller W R) where
  v := o.thenMap (root B).inv
  e t := (a.val (1,t)).thenMap ((arrowMap B).val t)
  nat := by
    intro x y n f h z
    let g : (delta C).hom (1,x) (1,y) := (Arrow.ident 1,f)
    have m : (inj W).has g := ⟨Increasing.ident _,h⟩
    exact (congrArg ((arrowMap B).val x).app (a.natural g m z)).trans
      ((arrowMap B).natural f _)
  endpt := by
    intro t n i h z
    apply (root B).one n
    exact ((root B).right _).trans ((at_end B a o l t ⟨i,Nat.lt_succ_of_le h⟩ z).symm.trans
      (names B t _ _).symm)

theorem vread_zero (R : Space (lattice C)) (t : C.Obj) (z : (R.obj (0,t)).obj n) :
    (vread R t (0 : Fin 1)).app z = z := by
  have e : Arrow.pick (0 : Fin 1) = Arrow.ident 0 :=
    Arrow.ext fun i h => (Nat.eq_zero_of_le_zero h).symm
  have u (g : Arrow 0 0) (h : Increasing g) (p : g = Arrow.ident 0) :
      (act R g h (C.unit t)).app z = z := by subst g; exact R.ident z
  exact u _ _ e

theorem tag_value (t : C.Obj) (z : ((rectified R).obj (block 0 t)).obj n) :
    (root B).to.app ((takePoint (smaller W R) (block 0 t) (0 : Fin 1)).app z) =
      ((replacedObjects B).iso t).to.app (((ε (Ran.replace R)).val (0,t)).app z) :=
  (change_root B t _).trans (congrArg ((replacedObjects B).iso t).to.app
    ((corner_square (replacedObjects B) (t := t) (0 : Fin 1) z).trans (vread_zero _ _ _)))

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
