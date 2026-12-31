module
public import WeakUnits.AxisSaturationFibres

@[expose] public section

/-! # The walking-isomorphism test over every boundary detects completeness of the entire axis -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary Collapse.Wreath
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
open Rect.Prolong.Full (axis sample identityAt side AxisComplete axis_identity axis_iff)
open Pasting.Degeneracy (inject)
open Pasting.ComponentsOf (fibre_image inject_fibres)
variable {C : Cat} {W : Wide C} {S : Support C} {X : Pre (wreath C)}
    {A : Boundary (restrict W.step X) Z}
theorem full_axis_iff (d : A.Good S.wreathSystem) (k : KanObject Z) :
    AxisComplete (sample X) ↔ ∀ z, AxisComplete (sample (fixed d z)) := by
  constructor
  · intro h z
    refine ⟨(saturation_iff d k).mp h.test z,?_⟩
    intro t a b
    exact (identity_iff d z _).mp (h.contains (Subtype.val t)
      ((identity_iff d z _).mpr a) ((identity_iff d z _).mpr b))
  intro h
  refine ⟨(saturation_iff d k).mpr (fun z => (h z).test),?_⟩
  intro t a b
  let z := (A.proj (rep C.pt 3)).app t
  let v : (axis (sample (fixed d z)) 3).obj 0 := ⟨t,(Z.constant_zero z).symm⟩
  exact (identity_iff d z ((side (sample (fixed d z)) 1 2 (by decide) (by decide)).app v)).mpr
    ((h z).contains v ((identity_iff d z _).mp a) ((identity_iff d z _).mp b))

theorem walking_iff {T : Pre (theta (n+1))} {B : Boundary (restrict (site (n+1)) T) Z}
    (d : B.Good (thetaSystem (n+1))) (l : B.LiftsOver) (k : KanObject Z) :
    Complete (W := site n) (X := T) B ↔
      ∀ z, Walking (C := theta n) (fixed d z) := by
  refine (axis_iff d).symm.trans ((full_axis_iff d k).trans (forall_congr' fun z => ?_))
  exact (Rect.Direct.complete_iff.symm.trans (Direct.axis_eq (fixed d z)).symm).trans
    (walking_axis (fixed_segal d l z)).symm

end
end WeakUnits.Theta.Positive.Outer.Axes
