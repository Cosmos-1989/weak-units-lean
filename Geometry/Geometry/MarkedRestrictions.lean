module
public import Geometry.MarkedProjection

@[expose] public section

/-! # Marked restriction to pure shapes and rectangles -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

namespace MarkedSpace
open Disks (globes rectMarks rectDerived)
variable {C : Theta.Cat} {W : Wide C} {B : Collapses C} {P : Positive.Space W}
    {n : ℕ}

open Rect (rho)
variable {Q : Positive.Space (site n)} (A : Marking (globes n) Q) (T : Pre (theta n))

abbrev purePart := marked (PureSite.marking A) (T.pull (PureSite.incl n).toFun)
abbrev rectangular := marked (rectMarks A) (T.pull (rho n).toFun)

def pureChart : space (PureSite.marked A T).toSimp ≃ₜ purePart A T :=
  chart (PureSite.marking A) (T.pull (PureSite.incl n).toFun)

def rectChart : space (rectDerived A T).toSimp ≃ₜ rectangular A T :=
  chart (rectMarks A) (T.pull (rho n).toFun)

def coherent : C(strict A T, marked A T) :=
  via (strictChart A T) (chart A T) (PureSite.includeStrict A T)

def restrictPure : C(marked A T, purePart A T) :=
  via (chart A T) (pureChart A T) (PureSite.down A T)

def restrictRows : C(purePart A T, rectangular A T) :=
  via (pureChart A T) (rectChart A T) (PureSite.markedRows A T)

def direct : C(strict A T, rectangular A T) :=
  via (strictChart A T) (rectChart A T) (Disks.comparison A T)

theorem coherent_value (z) : (coherent A T z).val =
    realize (Ran.asDerived Q (restrict (site n) T)) z.val := by
  obtain ⟨x,rfl⟩ := (strictChart A T).surjective z
  unfold coherent
  rw [via_apply]
  exact square (PureSite.includeStrict A T) (A.valid T).incl (A.coherent T).incl
    (Ran.asDerived Q (restrict (site n) T)) rfl x

theorem pure_value (z) : (restrictPure A T z).val =
    realize (Ran.res (PureSite.incl n) Q (restrict (site n) T)) z.val := by
  obtain ⟨x,rfl⟩ := (chart A T).surjective z
  unfold restrictPure
  rw [via_apply]
  exact square (PureSite.down A T) (A.coherent T).incl (PureSite.marked A T).incl
    (Ran.res (PureSite.incl n) Q (restrict (site n) T)) rfl x

theorem rows_value (z) : (restrictRows A T z).val = realize (PureSite.rows Q T) z.val := by
  obtain ⟨x,rfl⟩ := (pureChart A T).surjective z
  unfold restrictRows
  rw [via_apply]
  exact square (PureSite.markedRows A T) (PureSite.marked A T).incl (rectDerived A T).incl
    (PureSite.rows Q T) rfl x

theorem direct_value (z) : (direct A T z).val =
    realize (Ran.coherent (rho n) Q (restrict (site n) T)) z.val := by
  obtain ⟨x,rfl⟩ := (strictChart A T).surjective z
  unfold direct
  rw [via_apply]
  exact square (Disks.comparison A T) (A.valid T).incl (rectDerived A T).incl
    (Ran.coherent (rho n) Q (restrict (site n) T)) rfl x

theorem factorization :
    (restrictRows A T).comp ((restrictPure A T).comp (coherent A T)) = direct A T := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,rows_value,pure_value,
      coherent_value,direct_value]
  have w := congrArg realize (PureSite.square Q T)
  rw [realize_comp,realize_comp] at w
  exact ConcreteCategory.congr_hom w z.val

end MarkedSpace
end
end WeakUnits.Geometry
