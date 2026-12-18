module
public import WeakUnits.InversePatterns
public import WeakUnits.SegalTransfer
public import WeakUnits.CompleteHoms

@[expose] public section

/-! # Invariance of all relative completeness conditions under weak equivalences -/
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

theorem Complete.transfer (k : Complete A) (g : Good A S.wreathSystem)
    (d : Good B S.wreathSystem) (p : Transform X Y) (w : ∀ x, HEquiv (p.val x)) :
    Complete B := by
  have a {n} (t : (ob X).obj n) :
      (p.val (susp C.pt)).app ((one X).app t) = (one Y).app ((p.val (pt C)).app t) :=
    p.natural ((wreath C).last _) _
  refine ⟨(complete_iff (f := one Y) (r := dom Y) dom_one (d.tests.source C.pt)).mpr
    ((inject_iff (f := one X) (g := one Y) a (w _) (w _)).mp
      ((complete_iff (f := one X) (r := dom X) dom_one (g.tests.source C.pt)).mp k.test)),?_⟩
  intro f h
  obtain ⟨t,rfl,l,r⟩ := pattern d h
  obtain ⟨s,u⟩ := (w (rep C.pt 3)).onto t
  have v (i j : Nat) (b : i ≤ j) (c : j ≤ 3) :
      (one Y).saturation.has ((sideAt Y i j b c).app t) ↔
        (one X).saturation.has ((sideAt X i j b c).app s) := by
    have e : (arr Y).cls ((p.val (susp C.pt)).app ((sideAt X i j b c).app s)) =
        (arr Y).cls ((sideAt Y i j b c).app t) :=
      (congrArg (arr Y).cls (p.natural (ray (allId C.pt 3) i j b c) s)).trans
        (congrArg (sideAt Y i j b c).components u)
    rw [← image_iff (f := one X) (g := one Y) a (w _) (w _), image_zero, image_zero, e]
  exact (v 1 2 _ _).mpr ((pattern_iff g k).mpr ⟨s,rfl,(v 0 2 _ _).mp l,(v 1 3 _ _).mp r⟩)

theorem Total.transfer {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) Z}
    {B : Boundary (restrict (site n) Y) L} (k : Total n X A)
    (g : Good A (Support.thetaSystem n)) (d : Good B (Support.thetaSystem n))
    (p : Transform X Y) (w : ∀ x, HEquiv (p.val x)) : Total n Y B := by
  induction n generalizing L Z with
  | zero => trivial
  | succ n ih =>
    exact ⟨k.first.transfer g d p w, ih (X := under X) (Y := under Y)
      k.next g.next d.next (p.pull (suspension _)) (fun _ => w _)⟩

theorem Total.replace {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) Z}
    (k : Total n X A) (g : Good A (Support.thetaSystem n)) (a : KanObject Z)
    (d : InjectiveFibrant Y) (p : Transform X Y) (w : ∀ x, HEquiv (p.val x)) :
    CompleteSegal Y := by
  have h := Core.segal g a d p w
  exact ⟨h,k.transfer g (good h (site n)) p w⟩
end
end Outer

end Positive
end WeakUnits.Theta
