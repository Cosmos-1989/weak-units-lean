module
public import WeakUnits.UnaryRows

@[expose] public section

/-! # Splitting a unary row at an arbitrary boundary of the lower path -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

namespace Row
variable {A : Ink K}

theorem head {e : Sigma E} (p : H (edge e) u v) : word v = e :: word u := cat p

theorem same (p : Row A i u x) (q : Row A i v y) (e : word u = word v) : x = y := by
  induction p generalizing v y with
  | single i a =>
    cases q with
    | single j b =>
      change [a] = [b] at e
      cases e; rfl
    | @cons _ t _ _ _ b _ s =>
      rw [head s] at e
      change [a] = _ at e
      have z := List.cons.inj e
      have h := (spelled t).pos
      rw [← z.2] at h
      exact (Nat.lt_irrefl _ h).elim
  | @cons i t w r s a m n k ih =>
    rw [head n] at e
    cases q with
    | single _ b =>
      change _ = [b] at e
      have h := (spelled t).pos
      rw [(List.cons.inj e).2] at h
      exact (Nat.lt_irrefl _ h).elim
    | cons b f p q =>
      rw [head p] at e
      obtain ⟨rfl,d⟩ := List.cons.inj e
      cases ih f d
      exact k.unique q

theorem unique (p : Row A i u x) (q : Row A i u y) : x = y := same p q rfl

theorem split (r : Row A i w z) (h : H u v w) :
    ∃ a b, Row A i u a ∧ Row A (i + (widths E).len u) v b ∧ H a b z := by
  obtain ⟨a,p⟩ := exists_row A i u
  obtain ⟨b,q⟩ := exists_row A (i + (widths E).len u) v
  obtain ⟨t,c⟩ := Product.across (x := a) (y := b) (by rw [p.src,q.src]; exact h.line.2.1)
  exact ⟨a,b,p,q,(unique (join p q h c rfl) r) ▸ c⟩

theorem rename (f : ∀ w, K w → G w) (r : Row A i u x) :
    Row (K := G) (fun j e => f _ (A j e)) i u ((Subst.rename f).act x) := by
  induction r with
  | single => exact .single _ _
  | cons e _ h j ih => exact .cons e ih h ((Subst.rename f).products j)

end Row

end Ribbon

end
end WeakUnits.Cells.Plane
