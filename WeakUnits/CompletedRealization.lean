module
public import WeakUnits.CompletedEquivalence
public import WeakUnits.MarkedLiftTrack

@[expose] public section

/-! # Complete marked realization on the positive site -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section
variable {X Y T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}

variable {G : Space (site n)} {D : Marking (globes n) G}

def realize (A : Marking (globes n) P) := Completion.obj (object A)

def send (a : Marking.Hom A B) : Transform (realize A) (realize B) :=
  Completion.map (a.push (Forms.thetaForms n))

def insert (A : Marking (globes n) P) : Mor P (restrict (site n) (realize A)) :=
  (label A).seq (arrow (site n) (Completion.unit (object A)))

theorem complete (A : Marking (globes n) P) : CompleteSegal (realize A) :=
  Completion.complete _

theorem send_unit (A : Marking (globes n) P) :
    send (Marking.Hom.unit A) = Transform.id (realize A) := by
  unfold send
  rw [Marking.Hom.push_unit,Completion.map_id]
  rfl

theorem send_comp (a : Marking.Hom A B) (b : Marking.Hom B D) :
    send (a.seq b) = (send a).thenMap (send b) := by
  unfold send
  rw [Marking.Hom.push_comp,Completion.map_seq]
  rfl

theorem natural (a : Marking.Hom A B) :
    (insert A).seq (arrow (site n) (send a)) = a.map.seq (insert B) :=
  (congrArg (fun f => (label A).seq (arrow (site n) f))
    (Completion.natural (a.push (Forms.thetaForms n)))).trans
      (congrArg (fun p => p.seq (arrow (site n) (Completion.unit (object B))))
        (a.natural (Forms.thetaForms n)))

theorem marked (A : Marking (globes n) P) : (A.valid (realize A)).has (insert A).plain :=
  ((A.post (Completion.unit (object A))).app ⟨_,A.label_marked (Forms.thetaForms n)⟩).property

def project (A : Marking (globes n) P) (T : Pre (theta n)) :
    Map ((realize A).maps T) (A.valid T).toSimp :=
  ((Completion.unit (object A)).into T).thenMap (A.select (Forms.thetaForms n) T)

theorem restrict_eq (A : Marking (globes n) P) (T : Pre (theta n)) :
    project A T = test A (insert A) (marked A) T := rfl

theorem lifting (A : Marking (globes n) P) (k : CompleteSegal T) :
    TrivialFibration (project A T) :=
  Pasting.TrivialFibration.seq (Completion.universal _ k)
    (A.lifting _ (Disks.tests k.fibrant.injective k.complete.tests))

theorem presents (A : Marking (globes n) P) : Presents A (insert A) (marked A) :=
  fun _ k => HEquiv.of_trivial (lifting _ k)

theorem on_source (a : Marking.Hom A B) (T : Pre (theta n)) :
    ((send a).into T).thenMap (project A T) = (project B T).thenMap (a.pre T) := by
  have h := congrArg (fun f => (f.into T).thenMap (A.select (Forms.thetaForms n) T))
    (Completion.natural (a.push (Forms.thetaForms n)))
  exact h.trans (congrArg (fun q => ((Completion.unit (object B)).into T).thenMap q)
    (a.natural_source (Forms.thetaForms n) T))

theorem on_target (A : Marking (globes n) P) (p : Transform X Y) :
    (p.out (realize A)).thenMap (project A Y) = (project A X).thenMap (A.post p) := rfl

theorem detects (a : Marking.Hom A B) : Pointwise (send a) ↔
    ∀ T, CompleteSegal T → HEquiv (a.pre T) := by
  constructor
  · intro k T t
    exact HEquiv.cancel_left (.of_trivial (lifting B t))
      (by rw [← on_source]; exact (k.local _ t).comp (.of_trivial (lifting _ t)))
  intro k
  have h : Local (send a) := by
    intro T t
    exact HEquiv.cancel_right (.of_trivial (lifting A t))
      (by rw [on_source]; exact (HEquiv.of_trivial (lifting _ t)).comp (k T t))
  exact h.pointwise (complete _) (complete _)
end
end Realization
end Positive
end WeakUnits.Theta
