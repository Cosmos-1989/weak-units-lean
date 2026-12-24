module
public import WeakUnits.BlockRoutes

@[expose] public section

/-! # Attaching optional unary sheets without introducing identity terms -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

open Paths Panel
variable {A B : Nat → Ink K} {t : List Nat}

/-- At height zero we keep the original tile. No identity is inserted. -/
inductive Front (A : Nat → Ink K) (x : Tile K) : Nat → Tile K → Prop where
  | zero : Front A x 0 x
  | add {n : Nat} {b z : Tile K} : Sheet A 0 x.src 0 n b → Vt b x z → Front A x n z

inductive Back (A : Nat → Ink K) (x : Tile K) : Nat → Tile K → Prop where
  | zero : Back A x 0 x
  | add {n : Nat} {b z : Tile K} : Sheet A 0 x.tgt 0 n b → Vt x b z → Back A x n z

theorem Front.exists_tile (A : Nat → Ink K) (x : Tile K) (m : Nat) : ∃ y, Front A x m y := by
  rcases Nat.eq_zero_or_pos m with rfl|h
  · exact ⟨_,.zero⟩
  obtain ⟨_,r⟩ := Sheet.exists_sheet A 0 x.src 0 h
  obtain ⟨_,p⟩ := Product.down (y := x) r.tgt
  exact ⟨_,.add r p⟩

theorem Back.exists_tile (A : Nat → Ink K) (x : Tile K) (m : Nat) : ∃ y, Back A x m y := by
  rcases Nat.eq_zero_or_pos m with rfl|h
  · exact ⟨_,.zero⟩
  obtain ⟨_,r⟩ := Sheet.exists_sheet A 0 x.tgt 0 h
  obtain ⟨_,p⟩ := Product.down (x := x) r.src.symm
  exact ⟨_,.add r p⟩

theorem Front.unique (p : Front A x m y) (q : Front A x m z) : y = z := by
  cases p with
  | zero => cases q with
    | zero => rfl
    | add s => exact (Nat.lt_irrefl _ s.pos).elim
  | add r h =>
    cases q with
    | zero => exact (Nat.lt_irrefl _ r.pos).elim
    | add s k => cases r.unique s; exact h.unique k

theorem Back.unique (p : Back A x m y) (q : Back A x m z) : y = z := by
  cases p with
  | zero => cases q with
    | zero => rfl
    | add s => exact (Nat.lt_irrefl _ s.pos).elim
  | add r h =>
    cases q with
    | zero => exact (Nat.lt_irrefl _ r.pos).elim
    | add s k => cases r.unique s; exact h.unique k

theorem Front.ends (p : Front A x m y) : y.src = x.src ∧ y.tgt = x.tgt := by
  cases p with
  | zero => exact ⟨rfl,rfl⟩
  | add r h => exact ⟨h.vertical.1.trans r.src,h.vertical.2.2⟩

theorem Back.ends (p : Back A x m y) : y.src = x.src ∧ y.tgt = x.tgt := by
  cases p with
  | zero => exact ⟨rfl,rfl⟩
  | add r h => exact ⟨h.vertical.1,h.vertical.2.2.trans r.tgt⟩

end Ribbon

end
end WeakUnits.Cells.Plane
