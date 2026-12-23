module
public import WeakUnits.SplitBands

@[expose] public section

/-! # Projection through rectangular interchange -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {x y z t r s u v a b c f g l m : Piece V}

namespace Cuts
variable {P Q R T : Cuts V}

theorem grid_forward (p : Vt x y a) (q : Vt z t b) :
    Across a b (Stack P Q) (Stack R T) l m →
      Stack (Across x z P R) (Across y t Q T) l m := by
  intro k
  cases k with
  | middle => exact .bind .middle .middle p q
  | left e f =>
    obtain ⟨i,j,s,r⟩ := e
    obtain ⟨_,_,u,v,w⟩ := square r q f
    exact .bind (.left i u) (.left j v) s w
  | right e f =>
    obtain ⟨i,j,s,r⟩ := e
    obtain ⟨_,_,u,v,w⟩ := square p s f
    exact .bind (.right i u) (.right j v) w r

variable (D : Widths U)
include D

theorem right_known (u : H x z r) (v : H y t s) (w : Vt r s c) (q : Vt z t b) :
    ∃ a, Vt x y a ∧ H a b c := by
  have e := v.horizontal.1
  rw [← w.vertical.2.1,← q.vertical.2.1] at e
  obtain ⟨_,p⟩ := Product.down (D.cancel_right u.horizontal.2 e)
  exact ⟨_,p,p.exchange (by decide) q u v w⟩

theorem left_known (u : H x z r) (v : H y t s) (w : Vt r s c) (p : Vt x y a) :
    ∃ b, Vt z t b ∧ H a b c := by
  have e := v.horizontal.1
  rw [← w.vertical.2.1,← p.vertical.2.1] at e
  obtain ⟨_,q⟩ := Product.down (D.cancel_left u.horizontal.2 e)
  exact ⟨_,q,p.exchange (by decide) q u v w⟩

theorem grid (p : Vt x y a) (q : Vt z t b)
    (p₁ : Sound P x) (p₂ : Sound Q y) :
    Across a b (Stack P Q) (Stack R T) =
      Stack (Across x z P R) (Across y t Q T) := by
  funext l m
  apply propext
  refine ⟨grid_forward p q,?_⟩
  rintro ⟨i,j,u,v⟩
  have mid := congrArg D.len p.vertical.2.1
  have cut := congrArg D.len u.vertical.2.1
  cases i with
  | middle =>
    cases j with
    | middle => cases p.unique u; cases q.unique v; exact .middle
    | left e =>
      have := D.short_left (p₂ e).horizontal.1
      omega
    | right _ f =>
      have := D.short_left f.horizontal.1
      omega
  | left e f =>
    have := D.short_left (p₁ e).horizontal.2
    cases j with
    | middle => omega
    | left g k =>
      obtain ⟨_,r,s⟩ := right_known D f k v q
      exact .left (.bind e g u r) s
    | right _ k =>
      have := D.short_left k.horizontal.1
      omega
  | right e f =>
    have := D.short_left f.horizontal.2
    cases j with
    | middle => omega
    | left g =>
      have := D.short_left (p₂ g).horizontal.1
      omega
    | right g k =>
      obtain ⟨_,r,s⟩ := left_known D f k u p
      exact .right (.bind e g r v) s

end Cuts

end
end WeakUnits.Cells.Plane
