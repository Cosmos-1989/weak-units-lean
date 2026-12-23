module
public import WeakUnits.LowerGlobes

@[expose] public section

/-! # Truncation for every compatible boundary assignment, including empty fibres -/
namespace WeakUnits.Theta.Positive.Outer
open Site Strings Collapse.Wreath Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Pasting.Arc (fibre atEnd)
open Pasting.Fillers (Acyclic Level between)
open Action (atPair hom)
noncomputable section
variable {C : Cat} {n m d : Nat} {X : Pre (wreath C)}

namespace UnitPaths

open Rect.Multi (Top)
variable {z w : C.Obj}

namespace Globe

open Collapse (topGlobe)

theorem inhabited {K : Simp} (h : ∀ _ : K.obj 0, Level n K) : Level n K := by
  cases n with
  | zero => exact truncated_if_inhabited K h
  | succ n => exact fun x y => h x x y

def relative (n : Nat) (X : Pre C) {x : C.Obj} (A : Part (yo x)) :=
  ∀ b, Level n (fibre (evaluate X A) b).toSimp

def boundaries (n : Nat) (S : Support C) (X : Pre C) (x : C.Obj) :=
  relative n X (S.proper x)

variable {Y : Pre (theta (n+1))}

theorem full_bound (u : HasBound d Y) :
    boundaries d (Support.thetaSystem (n+1)) Y (topGlobe (n+1)).obj := by
  unfold boundaries
  rw [← (topRim n).skeleton]
  intro b
  apply inhabited
  intro t
  have e : b = (evaluate Y ((height (n+1)).sk (topGlobe (n+1)).obj)).app t.val :=
    (t.property.trans ((space _ Y).constant_zero _)).symm
  let s := (topRim n).wallOf (X := Y) t.val
  have v : Bounded d ((topRim n).fibre Y s) := u t.val
  have j := (via ((topRim n).iso s).symm v).2
  unfold Rim.fixed at j
  have m : (topRim n).bound s = b := ((topRim n).bound_pair _).trans e.symm
  rw [m] at j
  exact j

end Globe

end UnitPaths
end
end WeakUnits.Theta.Positive.Outer
