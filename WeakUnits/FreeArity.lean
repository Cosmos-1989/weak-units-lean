module
public import WeakUnits.RootPredicate

@[expose] public section

/-! # Number of generator occurrences in a globular composite -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive
namespace Native

structure Arity (A : Layer S) where
  count : ∀ {a}, A.X a → Nat
  pos : ∀ {a} (x : A.X a), 0 < count x
  sum : ∀ {i a b c} (p : S.P i a b c) (x : A.X a) (y : A.X b),
    count (A.op p x y) = count x + count y

namespace Arity

variable {G : B → Type}

def leaves : ∀ {a}, Term S G a → Nat
  | _, .gen _ => 1
  | _, .mul _ x y => leaves x + leaves y

theorem positive (x : Term S G a) : 0 < leaves x := by
  induction x with
  | gen => exact Nat.zero_lt_one
  | mul _ _ _ l r => exact Nat.add_pos_left l _

theorem invariant {x y : Term S G a} (h : Eqn x y) :
    leaves x = leaves y := by
  induction h with
  | same => rfl
  | sym _ ih => exact ih.symm
  | seq _ _ ih hk => exact ih.trans hk
  | cong _ _ _ ih hk => simp only [leaves, ih, hk]
  | assoc => exact Nat.add_assoc _ _ _
  | exchange => simp only [leaves]; omega

def freeArity (S : Signature B d) (G : B → Type) : Arity (free S G) where
  count := Quotient.lift leaves fun _ _ h => invariant h
  pos x := Quotient.inductionOn x positive
  sum _ x y := Quotient.inductionOn₂ x y fun _ _ => rfl

theorem one (x : (free S G).X a) :
    (freeArity S G).count x = 1 ↔ ∃ y : G a, includeGen S y = x := by
  constructor
  · induction x using Quotient.inductionOn with
    | _ x =>
      cases x with
      | gen x => exact fun _ => ⟨x,rfl⟩
      | mul p x y =>
        change leaves x + leaves y = 1 → _
        have := positive x
        have := positive y
        omega
  · rintro ⟨y,rfl⟩
    rfl

def Split (x : A.X a) : Prop :=
  ∃ i b c, ∃ p : S.P i b c a, ∃ y z, A.op p y z = x

theorem split (x : (free S G).X a) (h : 1 < (freeArity S G).count x) : Split x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    cases x with
    | gen => exact False.elim (Nat.lt_irrefl 1 h)
    | mul p x y => exact ⟨_,_,_,p,Quotient.mk _ x,Quotient.mk _ y,rfl⟩

end Arity

end Native
end
end WeakUnits.Cells
