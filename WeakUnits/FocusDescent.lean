module
public import WeakUnits.FocusAction

@[expose] public section

/-! # Descent of the marked cut through horizontal and vertical equations -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {G : U.Ends → Type} {x y z t r s u v a b c f g l m : Tile G}

open Band

namespace Focus
open Stage
variable (W : Weight G) (after : Bool)

open Expression

def raw : ∀ {w}, Term U.next G w → Pair G
  | _,.gen g => base after (Tile.symbol g)
  | _,.mul (i := i) _ x y =>
    if i = 0 then lost G else grow (W.count (pack x)) (pack x) (pack y) (raw x) (raw y)

theorem across {a b c : U.Ends} (p : U.next.P 0 a b c) (x : Term U.next G a) (y : Term U.next G b) :
    raw W after (.mul p x y) = lost G := rfl

theorem down {a b c : U.Ends} (p : U.next.P 1 a b c) (x : Term U.next G a) (y : Term U.next G b) :
    raw W after (.mul p x y) =
      grow (W.count (pack x)) (pack x) (pack y) (raw W after x) (raw W after y) := rfl

theorem invariant {w : U.Ends} {x y : Term U.next G w} (e : Eqn x y) :
    raw W after x = raw W after y := by
  induction e with
  | same => rfl
  | sym _ h => exact h.symm
  | seq _ _ h k => exact h.trans k
  | cong _ f g h k => simp only [raw,pack_eq f,pack_eq g,h,k]
  | assoc p _ q _ x y z =>
    rcases direction p with rfl|rfl
    · rfl
    simp only [down,W.add (Expression.join p x y)]
    exact associative (Expression.join p x y) (Expression.join q y z) _ _ _ _ _
  | exchange ij p q r _ _ _ x y z w =>
    rcases direction p with rfl|rfl <;> rcases direction r with rfl|rfl
    · contradiction
    · contradiction
    · rw [across,down,across,across,blank_pair]
    · contradiction

def locate (x : Tile G) : Pair G :=
  Quotient.lift (raw W after) (fun _ _ e => invariant W after e) x.val

theorem letter {w : U.Ends} (g : G w) : locate W after (Tile.symbol g) = base after (Tile.symbol g) := rfl

theorem vertical (p : Vt x y z) :
    locate W after z = grow (W.count x) x y (locate W after x) (locate W after y) := by
  cases p with | join p x y => exact Quotient.inductionOn₂ x y fun _ _ => rfl

theorem horizontal (p : H x y z) : locate W after z = lost G := by
  cases p with | join p x y => exact Quotient.inductionOn₂ x y fun _ _ => rfl

end Focus

end
end WeakUnits.Cells.Plane
