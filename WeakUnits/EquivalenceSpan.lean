module
public import WeakUnits.RowFunctorial

@[expose] public section

/-! # Realizing a span of pointwise equivalences by a single map to an injective target -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
noncomputable section

theorem at_entry {a b : Transform X Y}
    (h : (X.maps Y).cls a.plain = (X.maps Y).cls b.plain) (x : C.Obj) :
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

theorem span (p : Transform X Y) (q : Transform X Z) (w : ∀ x, HEquiv (p.val x))
    (d : ∀ x, HEquiv (q.val x)) (k : InjectiveFibrant Z) :
    ∃ f : Transform Y Z, ∀ x, HEquiv (f.val x) := by
  obtain ⟨s,e⟩ := (Entire.into_equiv w k).onto q.plain
  rw [← Transform.plain_forget s] at e
  refine ⟨Transform.forget s,fun x => HEquiv.cancel_left (w x) ?_⟩
  exact HEquiv.transport (at_entry (a := p.thenMap (Transform.forget s)) (b := q) e x).symm (d x)

end
end Row

end Positive
end WeakUnits.Theta
