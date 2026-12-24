module
public import WeakUnits.SmallContraction

@[expose] public section

/-! # Monotonicity of arbitrary nonnegative generator weights under all proper subpastings -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Native.Diagram Theta.Positive.PureSite Native.FreeSource
variable {p q : Alphabet.Word (two G)}

variable (W : Weight G)

/-- Lexicographic dominance can be tested one word at a time, using positive
    scalar arities already known to detect every proper subpasting. -/
def scale (n : Nat) : Arity (free U.next G) where
  count := fun {a} t => W.count ⟨a,t⟩ * n + area (G := G) ⟨a,t⟩
  pos := fun {a} t => Nat.add_pos_right _ (area_pos (G := G) ⟨a,t⟩)
  sum := by
    intro i a b c h x y
    have f := Product.join (A := free U.next G) h x y
    have k : area (G := G) ⟨c,(free U.next G).op h x y⟩ =
        area (G := G) ⟨a,x⟩ + area (G := G) ⟨b,y⟩ := f.count (Arity.freeArity _ _)
    rw [W.add f,k,Nat.add_mul]
    omega

theorem scaled (n : Nat) (e : PureSite.Term.Direct (pureNerve (two G)) q p) :
    W.count (readDisk q) * n + area (readDisk q) <
      W.count (readDisk p) * n + area (readDisk p) := by
  exact Diagram.ranked (Measured.step (A := objects O) (by decide)
    (Measured.step (A := U) (by decide) (constant_measured (free U.next G) (scale W n)))) e

theorem nonincrease (e : PureSite.Term.Direct (pureNerve (two G)) q p) :
    W.count (readDisk q) ≤ W.count (readDisk p) := by
  apply Nat.le_of_not_gt
  intro h
  have u := scaled W (area (readDisk p)) e
  have v := Nat.mul_le_mul_right (area (readDisk p)) h
  rw [Nat.succ_mul] at v
  omega

theorem through_factors (e : PureSite.Term.Factor (pureNerve (two G)) q p) :
    W.count (readDisk q) ≤ W.count (readDisk p) := by
  induction e with
  | single e => exact nonincrease W e
  | tail _ e k => exact Nat.le_trans k (nonincrease W e)

theorem area_decrease (e : PureSite.Term.Direct (pureNerve (two G)) q p) :
    area (readDisk q) < area (readDisk p) := Diagram.ranked (letters₂ G).measured e

end Panel

end
end WeakUnits.Cells.Plane
