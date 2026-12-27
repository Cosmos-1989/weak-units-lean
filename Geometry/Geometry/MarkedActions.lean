module
public import Geometry.MarkedRestrictions

@[expose] public section

/-! # Actions of marked maps and target maps on realized comparisons -/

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

section
variable {P' : Positive.Space W} {A : Marking B P} {A' : Marking B P'}
    {X Y : Pre C}

def before (a : Marking.Hom A A') (X : Pre C) : C(marked A' X, marked A X) :=
  via (chart A' X) (chart A X) (a.before X)

def after (A : Marking B P) (f : Transform X Y) : C(marked A X, marked A Y) :=
  via (chart A X) (chart A Y) (A.after f)

def pre (a : Marking.Hom A A') (X : Pre C) : C(strict A' X, strict A X) :=
  via (strictChart A' X) (strictChart A X) (a.pre X)

def post (A : Marking B P) (f : Transform X Y) : C(strict A X, strict A Y) :=
  via (strictChart A X) (strictChart A Y) (A.post f)

theorem before_value (a : Marking.Hom A A') (X : Pre C) (z) :
    (before a X z).val = realize (Ran.contramap a.map (restrict W X)).induce z.val := by
  obtain ⟨x,rfl⟩ := (chart A' X).surjective z
  unfold before
  rw [via_apply]
  exact square (a.before X) (A'.coherent X).incl (A.coherent X).incl
    (Ran.contramap a.map (restrict W X)).induce rfl x

theorem after_value (A : Marking B P) (f : Transform X Y) (z) :
    (after A f z).val = realize (Ran.into P (Theta.Positive.arrow W f)).induce z.val := by
  obtain ⟨x,rfl⟩ := (chart A X).surjective z
  unfold after
  rw [via_apply]
  exact square (A.after f) (A.coherent X).incl (A.coherent Y).incl
    (Ran.into P (Theta.Positive.arrow W f)).induce rfl x

theorem pre_value (a : Marking.Hom A A') (X : Pre C) (z) :
    (pre a X z).val = realize (a.map.into (restrict W X)) z.val := by
  obtain ⟨x,rfl⟩ := (strictChart A' X).surjective z
  unfold pre
  rw [via_apply]
  exact square (a.pre X) (A'.valid X).incl (A.valid X).incl
    (a.map.into (restrict W X)) rfl x

theorem post_value (A : Marking B P) (f : Transform X Y) (z) :
    (post A f z).val = realize ((Theta.Positive.arrow W f).out P) z.val := by
  obtain ⟨x,rfl⟩ := (strictChart A X).surjective z
  unfold post
  rw [via_apply]
  exact square (A.post f) (A.valid X).incl (A.valid Y).incl
    ((Theta.Positive.arrow W f).out P) rfl x
end

variable {Q R : Positive.Space (site n)} {A : Marking (globes n) Q}
    {D : Marking (globes n) R} {T U : Pre (theta n)}

def pullPure (a : Marking.Hom A D) :
    Marking.Hom (PureSite.marking A) (PureSite.marking D) :=
  ⟨a.map.pull (PureSite.incl n),a.keep⟩

theorem project_source (a : Marking.Hom A D) (T : Pre (theta n)) (x) :
    project A T (realize ((Realization.send a).into T) x) = pre a T (project D T x) := by
  unfold pre project
  simp only [ContinuousMap.comp_apply,Homeomorph.coe_toContinuousMap]
  rw [via_apply]
  exact congrArg (strictChart A T)
    (square _ _ _ _ (Realization.on_source a T) x)

theorem project_target (A : Marking (globes n) Q) (f : Transform T U) (x) :
    project A U (realize (f.out (Realization.realize A)) x) = post A f (project A T x) := by
  unfold post project
  simp only [ContinuousMap.comp_apply,Homeomorph.coe_toContinuousMap]
  rw [via_apply]
  exact congrArg (strictChart A U)
    (square _ _ _ _ (Realization.on_target A f) x)

end MarkedSpace
end
end WeakUnits.Geometry
