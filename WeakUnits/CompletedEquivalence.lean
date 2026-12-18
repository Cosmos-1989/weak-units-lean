module
public import WeakUnits.CompleteReflector

@[expose] public section

/-! # Equivalences detected after complete Segal replacement -/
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

def Pointwise (f : Transform X Y) := ∀ x, HEquiv (f.val x)

theorem Pointwise.local {a : Transform X Y} (h : Pointwise a) : Local a :=
  fun _ k => Entire.into_equiv h k.fibrant.injective

theorem at_shape {a b : Transform X Y}
    (h : (X.maps Y).cls a.plain = (X.maps Y).cls b.plain) (x : (theta n).Obj) :
    Homotopic (a.val x) (b.val x) := by
  have f {s t : (X.maps Y).obj 0} (p : Components.Path (X.maps Y).edges s t) :
      Homotopic ((Transform.forget s).val x) ((Transform.forget t).val x) := by
    induction p with
    | step e =>
      obtain ⟨u,rfl,rfl⟩ := e
      exact .step ⟨fun y v => (u.val x).app (y,v),fun i y v =>
        (u.val x).natural i (y,v),fun _ => rfl,fun _ => rfl⟩
    | rev _ e => exact .symm e
    | concat _ _ e g => exact .trans e g
  exact f (Quotient.exact h)

theorem Local.inverse {a : Transform X Y} (h : Local a)
    (k : CompleteSegal X) (l : CompleteSegal Y) :
    ∃ b : Transform Y X, (X.maps X).cls (a.thenMap b).plain =
      (X.maps X).cls (Transform.id X).plain ∧ (Y.maps Y).cls (b.thenMap a).plain =
      (Y.maps Y).cls (Transform.id Y).plain := by
  obtain ⟨s,e⟩ := (h X k).onto (Transform.id X).plain
  rw [← Transform.plain_forget s] at e
  exact ⟨Transform.forget s,e,(h _ l).one (congrArg (a.out X).components e)⟩

theorem Local.pointwise {a : Transform X Y} (h : Local a)
    (k : CompleteSegal X) (l : CompleteSegal Y) : Pointwise a := by
  obtain ⟨b,e,f⟩ := h.inverse k l
  exact fun x => ⟨b.val x,at_shape e x,at_shape f x⟩

namespace Completion

theorem detects (f : Transform X Y) : Local f ↔ Pointwise (map f) :=
  (preserves_iff _).symm.trans
    ⟨fun h => h.pointwise (complete _) (complete _),Pointwise.local⟩

theorem idempotent (X : Pre (theta n)) : Pointwise (unit (obj X)) :=
  (equivalence _).pointwise (complete _) (complete _)

theorem action (X : Pre (theta n)) : Pointwise (map (unit X)) :=
  (detects _).mp (equivalence _)

end Completion
end
end Realization
end Positive
end WeakUnits.Theta
