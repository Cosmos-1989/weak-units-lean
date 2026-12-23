module
public import WeakUnits.RecoverSegal

@[expose] public section

/-! # Testing the outer completeness condition on the rectangular axis -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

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

namespace Full

open Unital.Extension.Pin (unital_spine)
variable {Y Z : Pre (delta C)}

open Pasting.Degeneracy (inject)
open Pasting.ComponentsOf (inject_iff image_iff image_zero complete_iff)
open Outer (ob arr dom cod one dom_one Complete)
open Outer.Action (sideAt pattern pattern_iff)
variable {X : Pre (wreath C)} {A : Boundary (restrict W.step X) K} {S : Support C}

abbrev axis (Y : Pre (delta C)) (m : Nat) : Simp := Y.obj (m,C.pt)
def identityAt (Y : Pre (delta C)) : Map (axis Y 0) (axis Y 1) :=
  Y.act (Pasting.Graph.collapse 1,C.unit C.pt)
def side (Y : Pre (delta C)) (i j : Nat) (h : i ≤ j) (l : j ≤ 3) :
    Map (axis Y 3) (axis Y 1) := Y.act (endpoints i j h l,C.unit C.pt)

/-- The identity subspace is a union of components up to equivalence,
and contains the middle edge of each two-out-of-six diagram. -/
structure AxisComplete (Y : Pre (delta C)) : Prop where
  test : HEquiv (inject (identityAt Y))
  contains : ∀ t : (axis Y 3).obj 0,
    (identityAt Y).saturation.has ((side Y 0 2 (by decide) (by decide)).app t) →
    (identityAt Y).saturation.has ((side Y 1 3 (by decide) (by decide)).app t) →
    (identityAt Y).saturation.has ((side Y 1 2 (by decide) (by decide)).app t)

theorem axis_identity (X : Pre (wreath C)) :
    identityAt (sample X) = one X :=
  congrArg (fun u => X.act (x := susp C.pt) (y := pt C) u) ((wreath C).unique _)

theorem axis_iff (g : A.Good S.wreathSystem) : AxisComplete (sample X) ↔ Complete A := by
  have e := complete_iff (f := one X) (r := dom X) dom_one (g.tests.source C.pt)
  constructor
  · intro k
    have u := k.test
    have v := k.contains
    rw [axis_identity] at u v
    refine ⟨e.mpr u,?_⟩
    intro f h
    obtain ⟨t,rfl,a,b⟩ := pattern g h
    exact v t a b
  intro k
  constructor
  · rw [axis_identity]
    exact e.mp k.test
  intro t
  rw [axis_identity]
  exact fun a b => (pattern_iff g k).mpr ⟨t,rfl,a,b⟩


end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
