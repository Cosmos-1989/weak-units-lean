module
public import WeakUnits.PortLetters

@[expose] public section

/-! # Exterior sides of named operations and the neighbours of a unary operation -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

def InvariantIn (D : Widths U) (α : Sigma G) (i k : Nat) (l n : List (Sigma G)) :=
  (l = [] ↔ n = []) ∧ (unary D (Tile.symbol α.2) → l.getLast? = n.getLast? ∧ (l = [] → i = k))

def InvariantOut (D : Widths U) (α : Sigma G) (j r : Nat) (m h : List (Sigma G)) :=
  (m = [] ↔ h = []) ∧ (unary D (Tile.symbol α.2) → m.head? = h.head? ∧ (m = [] → j = r))

theorem InvariantIn.add (p : InvariantIn D α i k l n) (t : Nat) :
    InvariantIn D α (t+i) (t+k) l n :=
  ⟨p.1,fun u => ⟨(p.2 u).1,fun e => congrArg (t+·) ((p.2 u).2 e)⟩⟩

theorem InvariantOut.add (p : InvariantOut D α j r m h) (t : Nat) :
    InvariantOut D α (t+j) (t+r) m h :=
  ⟨p.1,fun u => ⟨(p.2 u).1,fun e => congrArg (t+·) ((p.2 u).2 e)⟩⟩

theorem InvariantIn.extend (p : InvariantIn D α i k l n) (a : travel D x j i m)
    (b : travel D x r k h) : InvariantIn D α j r (m ++ l) (h ++ n) := by
  have s := List.append_ne_nil_of_left_ne_nil (nonnil a) l
  have t := List.append_ne_nil_of_left_ne_nil (nonnil b) n
  refine ⟨iff_of_false s t,fun u => ⟨?_,fun e => (s e).elim⟩⟩
  rw [List.getLast?_append,List.getLast?_append,← (p.2 u).1]
  cases e : l.getLast? with
  | none =>
    obtain rfl := (p.2 u).2 (List.getLast?_eq_none_iff.mp e)
    rw [output_port a b]
  | some => rfl

theorem InvariantOut.extend (p : InvariantOut D α j r m h) (a : travel D x j i l)
    (b : travel D x r k n) : InvariantOut D α i k (m ++ l) (h ++ n) := by
  have s : m ++ l ≠ [] := fun e => nonnil a (List.append_eq_nil_iff.mp e).2
  have t : h ++ n ≠ [] := fun e => nonnil b (List.append_eq_nil_iff.mp e).2
  refine ⟨iff_of_false s t,fun u => ⟨?_,fun e => (s e).elim⟩⟩
  rw [List.head?_append,List.head?_append,← (p.2 u).1]
  cases e : m.head? with
  | none =>
    obtain rfl := (p.2 u).2 (List.head?_eq_none_iff.mp e)
    rw [input_port a b]
  | some => rfl

end Paths

end
end WeakUnits.Cells.Plane
