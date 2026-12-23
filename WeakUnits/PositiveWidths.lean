module
public import WeakUnits.EdgeSpelling

@[expose] public section

/-! # Positive width and unique cuts in the underlying paths -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

/-- The facts about paths needed to compare vertical and horizontal splits. -/
structure Widths (U : Layer (objects O).next) where
  len : Piece U → Nat
  pos : ∀ x, 0 < len x
  add : ∀ {x y z}, H x y z → len z = len x + len y
  cut : ∀ {x y u v z}, H x y z → H u v z → len x = len u → x = u ∧ y = v

namespace PathCode
variable {E : (objects O).Ends → Type}

theorem word_injective : Function.Injective (word (E := E)) := by
  intro x y e
  have q := spelled x
  rw [e] at q
  exact q.unique (spelled y)

def widths (E : (objects O).Ends → Type) : Widths (paths E) where
  len x := (word x).length
  pos x := (spelled x).pos
  add h := (congrArg List.length (cat h)).trans List.length_append
  cut p q h := by
    have t := List.append_inj ((cat p).symm.trans (cat q)) h
    exact ⟨word_injective t.1,word_injective t.2⟩

end PathCode

namespace Widths
variable (D : Widths U) {x y z u v : Piece U}

theorem short_left (p : H x y z) : D.len x < D.len z :=
  Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (D.pos y)) (D.add p).symm

theorem short_right (p : H x y z) : D.len y < D.len z :=
  Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_left (D.pos x)) (D.add p).symm

theorem cut_from_right (p : H x y z) (q : H u v z) (e : D.len y = D.len v) :
    x = u ∧ y = v :=
  D.cut p q (by have := D.add p; have := D.add q; omega)

include D in
theorem cancel_right (p : H x y z) (q : H u y z) : x = u :=
  (D.cut_from_right p q rfl).1

include D in
theorem cancel_left (p : H x y z) (q : H x v z) : y = v :=
  (D.cut p q rfl).2

end Widths

end
end WeakUnits.Cells.Plane
