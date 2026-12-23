module
public import WeakUnits.ReadIntervals
public import WeakUnits.IdentityDensity

@[expose] public section

/-! # Comparison with the interval factorization of the positive spine -/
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

open Pasting.Over.Fields (Record)
open Boundary

variable (S : Shape C)

def collectRows :=
  (((Ran.Strict.compare (index C) R).val S).thenMap
    ((Ran.value (index C) R S).restrict (includeIntervals (idC C) S))).thenMap
      (readRows O S).onLimit

theorem collect_equiv (k : Fibrant R) (h : Segal R) : HEquiv (collectRows O S) :=
  ((Ran.Strict.weak (F := index C) k S).comp
    (restriction_equiv (idC C) S (Ran.value (index C) R S))).comp
      (intervals_equiv O S k h)

theorem undo_frame (a : Nat) (t : C.Obj) (z : ((extended R).obj (block a t)).obj n) :
    (frame O a t).inv.app ((read R a t).app (((ε R).val (a,t)).app z)) =
      ((boundary R).spine (block a t)).map.app z := by
  change (frame O a t).inv.app ((((ε R).val (a,t)).thenMap (read R a t)).app z) = _
  rw [← spine_square O]
  exact (frame O a t).left _

theorem collect_eq :
    collectRows O S =
      ((intervalUnit (boundary R) (idC C) S).seq
        (readDiagram (boundary R) (idC C) S).induce).map.thenMap
          (Ran.forgetPoint (barBase (boundary R) (idC C) S)).to := by
  apply Map.ext
  intro n t
  refine Bar.Cone.ext fun p u => ?_
  exact congrArg (coordinates (boundary R) p.first).to.app
    (undo_frame O p.first.val.src.1 p.first.val.src.2
      (((extended R).act p.first.val.arrow p.first.val.pos).app
        (((extended R).obj S).act u t)))

include O in
theorem spine_of_collect (c : HEquiv (collectRows O S))
    (e : ∀ t, KanFibration ((boundary R).endpoint t)) :
    HEquiv ((boundary R).spine S).map := by
  rw [collect_eq, factor_interval] at c
  have d := HEquiv.cancel_right (.of_iso (Ran.forgetPoint
    (barBase (boundary R) (idC C) S))) c
  have g := Pasting.Over.Equiv.forget (combine_equiv (boundary R) (allPoints S) e)
  have f := Pasting.Over.Equiv.forget
    (family_equiv (boundary R) (idC C) S fun j => identity_dense _ _)
  exact HEquiv.cancel_right f (HEquiv.cancel_right g d)

include O in
theorem spine_equiv (k : Fibrant R) (h : Segal R)
    (e : ∀ t, KanFibration ((boundary R).endpoint t)) :
    HEquiv ((boundary R).spine S).map :=
  spine_of_collect O S (collect_equiv O S k h) e

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
