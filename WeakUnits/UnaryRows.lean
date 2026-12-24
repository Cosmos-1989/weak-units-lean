module
public import WeakUnits.StraightRoutes

@[expose] public section

/-! # One typed unary box at each edge of a positive path -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

def loop (e : Sigma E) : (paths E).Ends := ⟨(edge e).wall,(edge e).val,(edge e).val⟩

abbrev Ink (K : (paths E).Ends → Type) := Nat → ∀ e : Sigma E, K (loop e)

/-- The first parameter is the position of the first input wire. -/
inductive Row (A : Ink K) : Nat → Piece (paths E) → Tile K → Prop where
  | single (i : Nat) (e : Sigma E) : Row A i (edge e) (Tile.symbol (A i e))
  | cons {i : Nat} {u v : Piece (paths E)} {x y : Tile K} (e : Sigma E) : Row A (i+1) u x → H (edge e) u v →
    H (Tile.symbol (A i e)) x y → Row A i v y

namespace Row
variable {A : Ink K}

theorem facts (p : Row A i u x) : x.src = u ∧ Paths.Straight (widths E) 1 x := by
  induction p with
  | single i e => exact ⟨rfl,.single _ rfl rfl⟩
  | cons e _ l h ih =>
    have s := h.horizontal.1
    rw [ih.1] at s
    exact ⟨s.unique l,.across h (.single _ rfl rfl) ih.2⟩

theorem src (p : Row A i u x) : x.src = u := p.facts.1
theorem tgt (p : Row A i u x) : x.tgt = u := p.facts.2.boundary.trans p.src

theorem exists_row (A : Ink K) (i : Nat) (u : Piece (paths E)) : ∃ x, Row A i u x := by
  have h := spelled u
  generalize word u = l at h
  induction h generalizing i with
  | single e => exact ⟨_,.single i e⟩
  | cons e _ p ih =>
    obtain ⟨x,r⟩ := ih (i+1)
    obtain ⟨y,s⟩ := Product.across (x := Tile.symbol (A i e)) (y := x)
      (by rw [r.src]; exact p.line.2.1)
    exact ⟨y,.cons e r p s⟩

theorem join (p : Row A i u x) (q : Row A j v y) (l : H u v w) (h : H x y z)
    (e : j = i + (widths E).len u) : Row A i w z := by
  induction p generalizing w z with
  | single i a =>
    subst j
    exact .cons a q l h
  | cons a r g k ih =>
    obtain ⟨_,s⟩ := Product.along (i := 0) rfl (g.line.2.2.symm.trans l.line.2.1)
    have t := g.assoc l s
    obtain ⟨_,b,c⟩ := h_assoc k h
    exact .cons a (ih s b (by rw [e,(widths E).add g,← Nat.add_assoc]; rfl)) t c

end Row

end Ribbon

end
end WeakUnits.Cells.Plane
