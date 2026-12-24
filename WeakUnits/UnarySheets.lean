module
public import WeakUnits.RowSplitting

@[expose] public section

/-! # Positive rectangular blocks with specified generators at every position -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

/-- A block starting at port i and height j. Its height is positive. -/
inductive Sheet (A : Nat → Ink K) (i : Nat) (u : Piece (paths E)) (j : Nat) : Nat → Tile K → Prop
  | one {x : Tile K} : Row (A j) i u x → Sheet A i u j 1 x
  | snoc {n : Nat} {x y z : Tile K} : Sheet A i u j n x → Row (A (j+n)) i u y →
      Vt x y z → Sheet A i u j (n+1) z

namespace Sheet
variable {A : Nat → Ink K} {k : Nat}

theorem pos (p : Sheet A i u j n x) : 0 < n := by cases p <;> exact Nat.zero_lt_succ _

theorem facts (p : Sheet A i u j n x) :
    x.src = u ∧ Paths.Straight (widths E) n x := by
  induction p with
  | one r => exact r.facts
  | snoc _ q h ih => exact ⟨h.vertical.1.trans ih.1,.down h ih.2 q.facts.2⟩

theorem src (p : Sheet A i u j n x) : x.src = u := p.facts.1
theorem tgt (p : Sheet A i u j n x) : x.tgt = u := p.facts.2.boundary.trans p.src

theorem exists_sheet (A : Nat → Ink K) (i : Nat) (u : Piece (paths E)) (j : Nat) (h : 0 < n) :
    ∃ x, Sheet A i u j n x := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ h).elim
  | succ n =>
    clear h
    induction n with
    | zero =>
      obtain ⟨_,p⟩ := Row.exists_row (A j) i u
      exact ⟨_,.one p⟩
    | succ n ih =>
      obtain ⟨x,p⟩ := ih
      obtain ⟨y,q⟩ := Row.exists_row (A (j+(n+1))) i u
      obtain ⟨z,r⟩ := Product.down (p.tgt.trans q.src.symm)
      exact ⟨z,.snoc p q r⟩

theorem unique (p : Sheet A i u j n x) (q : Sheet A i u j n y) : x = y := by
  induction p generalizing y with
  | one r =>
    cases q with
    | one s => exact r.unique s
    | snoc s => exact (Nat.lt_irrefl _ s.pos).elim
  | snoc r s t ih =>
    cases q with
    | one => exact (Nat.lt_irrefl _ r.pos).elim
    | snoc l v h =>
      cases ih l
      cases s.unique v
      exact t.unique h

theorem rename (f : ∀ w, K w → G w) (p : Sheet A i u j n x) :
    Sheet (K := G) (fun d a e => f _ (A d a e)) i u j n ((Subst.rename f).act x) := by
  induction p with
  | one r => exact .one (r.rename f)
  | snoc _ r s ih => exact .snoc ih (r.rename f) ((Subst.rename f).products s)

end Sheet

end Ribbon

end
end WeakUnits.Cells.Plane
