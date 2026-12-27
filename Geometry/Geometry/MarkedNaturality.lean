module
public import Geometry.MarkedActions

@[expose] public section

/-! # Naturality in both arguments on the three sites -/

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
variable {Q R : Positive.Space (site n)} {A : Marking (globes n) Q}
    {D : Marking (globes n) R} {T U : Pre (theta n)}

theorem coherent_source (a : Marking.Hom A D) (T : Pre (theta n)) (z) :
    coherent A T (pre a T z) = before a T (coherent D T z) := by
  apply Subtype.ext
  rw [coherent_value,pre_value,before_value,coherent_value]
  exact square _ _ _ _ (Ran.coherent_input (Ran.identical (site n)) a.map (restrict _ T)) z.val

theorem coherent_target (A : Marking (globes n) Q) (f : Transform T U) (z) :
    coherent A U (post A f z) = after A f (coherent A T z) := by
  apply Subtype.ext
  rw [coherent_value,post_value,after_value,coherent_value]
  exact square _ _ _ _ (Ran.coherent_target (Ran.identical (site n)) Q
    (Theta.Positive.arrow (site n) f)) z.val

theorem pure_source (a : Marking.Hom A D) (T : Pre (theta n)) (z) :
    restrictPure A T (before a T z) =
      before (pullPure a) (T.pull (PureSite.incl n).toFun) (restrictPure D T z) := by
  apply Subtype.ext
  rw [pure_value,before_value,before_value,pure_value]
  exact square _ _ _ _ (Ran.res_source (PureSite.incl n) a.map (restrict _ T)) z.val

theorem pure_target (A : Marking (globes n) Q) (f : Transform T U) (z) :
    restrictPure A U (after A f z) =
      after (PureSite.marking A) (f.pull (PureSite.incl n).toFun) (restrictPure A T z) := by
  apply Subtype.ext
  rw [pure_value,after_value,after_value,pure_value]
  exact square _ _ _ _ (Ran.res_target (PureSite.incl n) Q (Theta.Positive.arrow (site n) f)) z.val

theorem rows_source (a : Marking.Hom A D) (T : Pre (theta n)) (z) :
    restrictRows A T (before (pullPure a) (T.pull (PureSite.incl n).toFun) z) =
      before (Disks.moved a) (T.pull (rho n).toFun) (restrictRows D T z) := by
  apply Subtype.ext
  rw [rows_value,before_value,before_value,rows_value]
  exact square _ _ _ _ (Ran.res_source (PureSite.rectangles n) (a.map.pull (PureSite.incl n))
    ((restrict (site n) T).pull (PureSite.incl n))) z.val

theorem rows_target (A : Marking (globes n) Q) (f : Transform T U) (z) :
    restrictRows A U (after (PureSite.marking A) (f.pull (PureSite.incl n).toFun) z) =
      after (rectMarks A) (f.pull (rho n).toFun) (restrictRows A T z) := by
  apply Subtype.ext
  rw [rows_value,after_value,after_value,rows_value]
  exact square _ _ _ _ (Ran.res_target (PureSite.rectangles n) (Q.pull (PureSite.incl n))
    ((Theta.Positive.arrow (site n) f).pull (PureSite.incl n))) z.val

theorem direct_source (a : Marking.Hom A D) (T : Pre (theta n)) (z) :
    direct A T (pre a T z) = before (Disks.moved a) (T.pull (rho n).toFun) (direct D T z) := by
  apply Subtype.ext
  rw [direct_value,pre_value,before_value,direct_value]
  exact square _ _ _ _ (Ran.coherent_input (rho n) a.map (restrict _ T)) z.val

theorem direct_target (A : Marking (globes n) Q) (f : Transform T U) (z) :
    direct A U (post A f z) = after (rectMarks A) (f.pull (rho n).toFun) (direct A T z) := by
  apply Subtype.ext
  rw [direct_value,post_value,after_value,direct_value]
  exact square _ _ _ _ (Ran.coherent_target (rho n) Q (Theta.Positive.arrow (site n) f)) z.val

end MarkedSpace
end
end WeakUnits.Geometry
