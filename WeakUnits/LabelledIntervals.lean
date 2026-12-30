module
public import WeakUnits.InputWireSeams

@[expose] public section

/-! # Pure strings with a label on every nonempty interval -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

/-- Keep all interval labels. The endpoints alone need not determine
a factor. The multiplication law singles out the composite of any
consecutive block. -/
structure Blocks (R : Tile G → Tile G → Tile G → Prop) (n : Nat) where
  get : ∀ {a b : Nat}, a < b → b ≤ n → Tile G
  split : ∀ {a b c : Nat} (p : a < b) (q : b < c) (r : c ≤ n),
    R (get p (Nat.le_trans (Nat.le_of_lt q) r)) (get q r) (get (Nat.lt_trans p q) r)

namespace Blocks
variable {R : Tile G → Tile G → Tile G → Prop}

def single (s : Blocks R n) (i : Fin n) := s.get (Nat.lt_succ_self i.val) i.isLt

def all (s : Blocks R n) (w : 0 < n) := s.get w (Nat.le_refl _)

theorem ext {d : Fin 4} {s t : Blocks (Product (free U.next G) d) n}
    (h : ∀ i, s.single i = t.single i) : s = t := by
  have e {a b : Nat} (p : a < b) (v : b ≤ n) : s.get p v = t.get p v := by
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with rfl|q
      · exact h ⟨_,v⟩
      have f := s.split q (Nat.lt_succ_self b) v
      have r : s.get (Nat.lt_succ_self b) v = t.get (Nat.lt_succ_self b) v := h ⟨b,v⟩
      rw [ih q (by omega),r] at f
      exact f.unique (t.split q (Nat.lt_succ_self b) v)
  cases s
  cases t
  have w := funext fun a => funext fun b => funext fun p => funext fun q => e (a := a) (b := b) p q
  cases w
  rfl

theorem adjacent {d : Fin 4} (s : Blocks (Product (free U.next G) d) n) (i : Nat)
    (p : i+1 < n) : ∃ z, Product (free U.next G) d
      (s.single ⟨i,Nat.lt_of_succ_lt p⟩) (s.single ⟨i+1,p⟩) z :=
  ⟨_,s.split (Nat.lt_succ_self _) (Nat.lt_succ_self _) p⟩

end Blocks

structure Layout where
  width : Nat
  positive : 0 < width
  height : Fin width → Nat
  tall : ∀ i, 0 < height i

def Layout.proper (s : Layout) := 1 < s.width ∨ ∃ i, 1 < s.height i

structure Table (x : Tile G) where
  layout : Layout
  proper : layout.proper
  columns : Blocks H layout.width
  rows : ∀ i, Blocks Vt (layout.height i)
  whole : columns.all layout.positive = x
  column : ∀ i, columns.single i = (rows i).all (layout.tall i)

end
end WeakUnits.Cells.Plane.Tiling
