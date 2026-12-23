module
public import WeakUnits.CompleteTransfer

@[expose] public section

/-! # Reflection of relative completeness along pointwise equivalences -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

open Action (pattern pattern_iff sideAt)
open Pasting (HEquiv)
open Pasting.ComponentsOf (complete_iff image_iff image_zero inject_iff)
variable {Y : Pre (wreath C)} {B : Boundary (restrict W.step Y) L} {S : Support C}

theorem Complete.reflect (k : Complete B) (g : Good A S.wreathSystem)
    (d : Good B S.wreathSystem) (p : Transform X Y) (w : ∀ x, HEquiv (p.val x)) :
    Complete A := by
  have a {n} (t : (ob X).obj n) :
      (p.val (susp C.pt)).app ((one X).app t) = (one Y).app ((p.val (pt C)).app t) :=
    p.natural ((wreath C).last _) _
  refine ⟨(complete_iff (f := one X) (r := dom X) dom_one (g.tests.source C.pt)).mpr
    ((inject_iff (f := one X) (g := one Y) a (w _) (w _)).mpr
      ((complete_iff (f := one Y) (r := dom Y) dom_one (d.tests.source C.pt)).mp k.test)),?_⟩
  intro f h
  obtain ⟨s,rfl,l,r⟩ := pattern g h
  have v (i j : Nat) (b : i ≤ j) (c : j ≤ 3) :
      (one X).saturation.has ((sideAt X i j b c).app s) ↔
        (one Y).saturation.has ((sideAt Y i j b c).app ((p.val (rep C.pt 3)).app s)) := by
    have e : (p.val (susp C.pt)).app ((sideAt X i j b c).app s) =
        (sideAt Y i j b c).app ((p.val (rep C.pt 3)).app s) :=
      p.natural (ray (allId C.pt 3) i j b c) s
    rw [← image_iff (f := one X) (g := one Y) a (w _) (w _), e]
  exact (v 1 2 _ _).mpr ((pattern_iff d k).mpr ⟨_,rfl,(v 0 2 _ _).mp l,(v 1 3 _ _).mp r⟩)

theorem Total.reflect {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) Z}
    {B : Boundary (restrict (site n) Y) L} (k : Total n Y B)
    (g : Good A (Support.thetaSystem n)) (d : Good B (Support.thetaSystem n))
    (p : Transform X Y) (w : ∀ x, HEquiv (p.val x)) : Total n X A := by
  induction n generalizing L Z with
  | zero => trivial
  | succ n ih =>
    exact ⟨k.first.reflect g d p w, ih (X := under X) (Y := under Y)
      k.next g.next d.next (p.pull (suspension _)) (fun _ => w _)⟩


end
end Outer

end Positive
end WeakUnits.Theta
