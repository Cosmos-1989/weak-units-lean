module
public import WeakUnits.ProductUnits

@[expose] public section

/-! # Completeness of relative products over varying tuples of endpoints -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (KanFibration KanObject TrivialFibration HEquiv Sub)
variable {I : Type} {R : I → Simp} {T : I → Pre C} {A : Boundary (restrict W X) Z}
    {B : ∀ i, Boundary (restrict W (T i)) (R i)} {S : Support C}

namespace Pack

open Outer
variable {X : Pre (wreath C)} {T : I → Pre (wreath C)}
    {A : Boundary (restrict W.step X) Z}
    {B : ∀ i, Boundary (restrict W.step (T i)) (R i)}
    (p : Pack A B)

open Pasting.ComponentsOf (move_image)
theorem from_units {t : (arr X).obj n} (h : (one X).saturation.has t) : p.allUnits.has t :=
  fun i => move_image (j := Transport.arrows (p.proj i)) (i := Transport.objects (p.proj i))
    (f := one X) (g := one (T i)) (fun _ => (p.proj i).natural _ _) h

theorem units (d : ∀ i, Good (B i) S.wreathSystem) (c : ∀ i, Complete (B i)) :
    p.allUnits = (one X).saturation := by
  apply Pasting.Sub.ext
  intro n t
  refine ⟨fun h => ?_,p.from_units⟩
  let v : p.allUnits.toSimp.obj 0 := ⟨_,p.allUnits.stable (Arrow.pick 0) h⟩
  let b := (dom X).app v.val
  let y : p.allUnits.toSimp.obj 0 := ⟨_,p.from_units ((one X).sat b)⟩
  have u : p.allUnits.toSimp.cls y = p.allUnits.toSimp.cls v :=
    (HEquiv.of_trivial (p.trivial d c)).one (congrArg (ob X).cls (dom_one b))
  exact ⟨(ob X).cls b,congrArg p.allUnits.incl.components u⟩

include p in
theorem complete (d : ∀ i, Good (B i) S.wreathSystem) (c : ∀ i, Complete (B i)) :
    Complete A := by
  have k : TrivialFibration (p.allUnits.incl.thenMap (dom X)) := p.trivial d c
  rw [p.units d c] at k
  refine ⟨Pasting.Degeneracy.test_of_trivial (r := dom X) dom_one k,?_⟩
  intro t h
  rw [← p.units d c]
  exact fun i => (c i).contains _ (Transport.invertible (p.proj i) (B i) h)

theorem total {X : Pre (theta n)} {T : I → Pre (theta n)}
    {A : Boundary (restrict (site n) X) Z}
    {B : ∀ i, Boundary (restrict (site n) (T i)) (R i)}
    (p : Pack A B) (d : ∀ i, Good (B i) (Support.thetaSystem n))
    (c : ∀ i, Total n (T i) (B i)) : Total n X A := by
  induction n generalizing Z R with
  | zero => exact True.intro
  | succ n ih =>
    exact ⟨p.complete d (fun i => (c i).first),
      ih (p.next d) (fun i => (d i).next) (fun i => (c i).next)⟩
end Pack
end
end Boundary
end Positive
end WeakUnits.Theta
