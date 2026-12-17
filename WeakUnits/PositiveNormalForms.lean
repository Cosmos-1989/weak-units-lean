module
public import WeakUnits.RunEquality

@[expose] public section

/-! # Reduced arrows and initial objects in the components of the positive comma category -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

namespace Forms
open Runs
variable (F : Forms W)

noncomputable def start : Forms (Wide.all base) where
  reduced _ := True
  split _ := ⟨(),(),(),trivial,trivial,rfl⟩
  unique _ _ _ _ _ := ⟨Subsingleton.elim (α := Unit) _ _,heq_of_eq rfl,heq_of_eq rfl⟩

noncomputable def thetaForms : (n : Nat) → Forms (site n)
  | 0 => start
  | n+1 => (thetaForms n).wreath

/-- Morphisms in the comma category, including the actual positive map. -/
structure Over (W : Wide C) (p q : Key x) where
  val : C.hom p.1 q.1
  pos : W.has val
  triangle : C.mul p.2 val = q.2

inductive Joined (W : Wide C) : Key x → Key x → Prop
  | step {p q} : Over W p q → Joined W p q
  | rev {p q} : Joined W p q → Joined W q p
  | trans {p q l} : Joined W p q → Joined W q l → Joined W p l

theorem joins (p : Key x) : Joined W (F.code p.2) p :=
  .step ⟨F.leg p.2,F.allowed _,F.factor _⟩

theorem components (p q : Key x) : Joined W p q ↔ F.code p.2 = F.code q.2 := by
  constructor
  · intro h
    induction h with
    | step e =>
      rw [← e.triangle,F.stable _ e.pos]
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  intro h
  exact .trans (.rev (F.joins p)) (by rw [h]; exact F.joins q)

theorem initial (p : Key x) (h : F.reduced p.2) (q : Key x) (e : Joined W p q) :
    ∃ g : Over W p q, ∀ f, f = g := by
  have v := ((F.components p q).mp e).symm.trans (F.retract h)
  obtain ⟨u,t,k⟩ := (F.read q.2 v).2
  refine ⟨⟨u,t,k⟩,?_⟩
  rintro ⟨w,b,l⟩
  obtain rfl := F.leg_unique h t b (k.trans l.symm)
  rfl

theorem initial_components (n) (x : (theta n).Obj) (f : Key x) :
    ∃ r : Key x, (thetaForms n).reduced r.2 ∧ Joined (site n) r f ∧
      ∀ g, Joined (site n) f g → ∃ a : Over (site n) r g, ∀ b, b = a :=
  let H := thetaForms n
  ⟨H.code f.2,H.normal _,H.joins f,fun g h => H.initial _ (H.normal _) g (.trans (H.joins f) h)⟩

end Forms
end Positive
end WeakUnits.Theta
