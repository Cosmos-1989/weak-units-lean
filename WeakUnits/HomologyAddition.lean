module
public import WeakUnits.PrimitiveCycle

@[expose] public section

/-! # Addition on homology and linearity of the period pairing -/

namespace WeakUnits.Pasting.Integral
open Theta.Strings (endpoints triangle arrow_ext)
open Cylinder (const)
variable {X Y Z : Simp} {A B : Type}

open Integral.Sum

def Cycle.plus (a b : Cycle X) : Cycle X :=
  ⟨.add a.chain b.chain,fun f => by rw [eval,a.closed,b.closed,Int.add_zero]⟩

def Cycle.minus (a : Cycle X) : Cycle X :=
  ⟨.neg a.chain,fun f => by rw [eval,a.closed,Int.neg_zero]⟩

theorem Related.plus {a b c d : Cycle X} (h : Related a c) (k : Related b d) :
    Related (a.plus b) (c.plus d) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,k⟩ := k
  refine ⟨.add s t,fun g => ?_⟩
  simp only [Cycle.plus,eval,← h,← k]
  omega

theorem Related.minus {a b : Cycle X} (h : Related a b) : Related a.minus b.minus := by
  obtain ⟨s,h⟩ := h
  refine ⟨.neg s,fun g => ?_⟩
  simp only [Cycle.minus,eval,← h]
  omega

instance : Add (H₁ X) :=
  ⟨Quotient.lift₂ (fun a b => cls (a.plus b))
    (fun _ _ _ _ h k => equal.mpr (Related.plus h k))⟩

instance : Neg (H₁ X) :=
  ⟨Quotient.lift (fun a => cls a.minus) (fun _ _ h => equal.mpr (Related.minus h))⟩

theorem equal_eval {a b : Cycle X} (h : ∀ f, eval f a.chain = eval f b.chain) :
    cls a = cls b :=
  equal.mpr ⟨.zero,fun f => by rw [h,Int.sub_self]; rfl⟩

theorem add_comm (u v : H₁ X) : u + v = v + u := by
  refine Quotient.inductionOn₂ u v (fun a b => ?_)
  apply equal_eval
  exact fun _ => Int.add_comm _ _

theorem add_assoc (u v w : H₁ X) : u + v + w = u + (v + w) := by
  refine Quotient.inductionOn₃ u v w (fun a b c => ?_)
  apply equal_eval
  exact fun _ => Int.add_assoc _ _ _

theorem add_zero (u : H₁ X) : u + 0 = u := by
  refine Quotient.inductionOn u (fun a => ?_)
  apply equal_eval
  exact fun _ => Int.add_zero _

theorem add_inverse (u : H₁ X) : u + -u = 0 := by
  refine Quotient.inductionOn u (fun a => ?_)
  apply equal_eval
  exact fun _ => Int.add_right_neg _

theorem push_add (f : Map X Y) (u v : H₁ X) : push f (u + v) = push f u + push f v :=
  Quotient.inductionOn₂ u v (fun _ _ => rfl)

theorem Cocycle.plus (f : Cocycle X) (u v : H₁ X) :
    f.pair (u + v) = f.pair u + f.pair v :=
  Quotient.inductionOn₂ u v (fun _ _ => rfl)

end WeakUnits.Pasting.Integral
