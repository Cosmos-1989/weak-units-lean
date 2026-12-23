module
public import WeakUnits.ExpressionSeams

@[expose] public section

/-! # Recovering every horizontal decomposition from any chosen expression -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

abbrev Tile (G : U.Ends → Type) := Piece (free U.next G)

def splits (x : Piece V) : Cuts V := fun u v => H u v x

variable {G : U.Ends → Type} {x y z t r s u v a b c f g l m : Tile G}
    (D : Widths U)

namespace Expression
open Cuts

def extracted (x : Tile G) : Cuts (free U.next G) :=
  Quotient.lift seams (fun _ _ e => invariant D e) x.val

theorem correct (x : Tile G) : extracted D x = splits x := by
  funext a b
  apply propext
  constructor
  · rcases x with ⟨w,x⟩
    exact Quotient.inductionOn x (fun y k => sound y k)
  · intro k
    cases k with
    | join p x y =>
      exact Quotient.inductionOn₂ x y (fun _ _ => Across.middle)

include D in
theorem complete {a : U.Ends} (x : Term U.next G a) : seams x = splits (pack x) :=
  correct D (pack x)

end Expression

namespace Seam
open Expression Cuts
include D

theorem rigid (x : Tile G) : Rigid D (splits x) := by
  rw [← correct D]
  rcases x with ⟨a,x⟩
  exact Quotient.inductionOn x (Expression.rigid D)

theorem horizontal (p : H x y z) : splits z = Across x y (splits x) (splits y) := by
  rw [← correct D,← correct D,← correct D]
  cases p with
  | join q a b => exact Quotient.inductionOn₂ a b (fun x y => across q x y)

theorem vertical (p : Vt x y z) : splits z = Stack (splits x) (splits y) := by
  rw [← correct D,← correct D,← correct D]
  cases p with
  | join q a b => exact Quotient.inductionOn₂ a b (fun x y => stack q x y)

theorem separate (p : H x y z) (q : H a b z) :
    (a = x ∧ b = y) ∨ (∃ c, H a c x ∧ H c y b) ∨ (∃ c, H c b y ∧ H x c a) := by
  have h : splits z a b := q
  rw [horizontal D p] at h
  cases h with
  | middle => exact .inl ⟨rfl,rfl⟩
  | left i j => exact .inr (.inl ⟨_,i,j⟩)
  | right i j => exact .inr (.inr ⟨_,i,j⟩)

theorem distribute (p : Vt x y z) (q : H a b z) :
    ∃ r s u v, H r s x ∧ H u v y ∧ Vt r u a ∧ Vt s v b := by
  have h : splits z a b := q
  rw [vertical D p] at h
  obtain ⟨i,j,k,l⟩ := h
  exact ⟨_,_,_,_,i,j,k,l⟩

end Seam

end
end WeakUnits.Cells.Plane
