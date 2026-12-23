module
public import WeakUnits.UniqueSeam

@[expose] public section

/-! # Recursive seam extraction on typed two-dimensional terms -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Expression
open Cuts
variable {G : U.Ends → Type} {a b c : U.Ends}

def pack (x : Term U.next G a) : Piece (free U.next G) := ⟨a,Quotient.mk _ x⟩

theorem join (p : U.next.P i a b c) (x : Term U.next G a) (y : Term U.next G b) :
    Product (free U.next G) i (pack x) (pack y) (pack (.mul p x y)) :=
  .join p _ _

theorem direction (p : U.next.P i a b c) : i = 0 ∨ i = 1 := by
  have k : i.val < 2 := U.next.below p
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k) with t|t
  · exact .inr (Fin.ext t)
  exact .inl (Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t)))

def seams : ∀ {a}, Term U.next G a → Cuts (free U.next G)
  | _, .gen _ => fun _ _ => False
  | _, .mul (i := i) _ x y =>
    if i = 0 then Across (pack x) (pack y) (seams x) (seams y) else Stack (seams x) (seams y)

theorem across (p : U.next.P 0 a b c) (x : Term U.next G a) (y : Term U.next G b) :
    seams (.mul p x y) = Across (pack x) (pack y) (seams x) (seams y) := rfl

theorem stack (p : U.next.P 1 a b c) (x : Term U.next G a) (y : Term U.next G b) :
    seams (.mul p x y) = Stack (seams x) (seams y) := rfl

theorem sound (x : Term U.next G a) : Sound (seams x) (pack x) := by
  induction x with
  | gen => exact fun _ _ k => False.elim k
  | mul p x y l r =>
    rcases direction p with rfl|rfl
    · exact sound_across (join p x y) l r
    exact sound_stack (join p x y) l r

theorem rigid (D : Widths U) (x : Term U.next G a) : Rigid D (seams x) := by
  induction x with
  | gen => exact fun _ _ _ _ k => False.elim k
  | mul p x y l r =>
    rcases direction p with rfl|rfl
    · exact rigid_across D (sound x) l r
    exact rigid_stack D l r

theorem pack_eq {x y : Term U.next G a} (e : Eqn x y) : pack x = pack y :=
  congrArg (Piece.mk a (A := free U.next G)) (Quotient.sound (s := laws U.next G a) e)

theorem invariant (D : Widths U) {x y : Term U.next G a} (e : Eqn x y) : seams x = seams y := by
  induction e with
  | same => rfl
  | sym _ ih => exact ih.symm
  | seq _ _ ih jh => exact ih.trans jh
  | cong _ u v ih jh => simp only [seams,pack_eq u,pack_eq v,ih,jh]
  | assoc p _ q _ x y z =>
    rcases direction p with rfl|rfl
    · exact across_assoc (join p x y) (join q y z)
    exact stack_assoc
  | exchange ij p q r _ _ _ x y z w =>
    rcases direction p with rfl|rfl <;> rcases direction r with rfl|rfl
    · contradiction
    · contradiction
    · exact grid D (join p x y) (join q z w) (sound x) (sound y)
    · contradiction

end Expression

end
end WeakUnits.Cells.Plane
