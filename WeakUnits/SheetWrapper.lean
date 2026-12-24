module
public import WeakUnits.OptionalSheets

@[expose] public section

/-! # Boundary, connectedness and branch data of a padded operation -/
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

def Wrap (A B : Nat → Ink K) (m n : Nat) (x z : Tile K) :=
  ∃ y, Front A x m y ∧ Back B y n z

namespace Wrap

theorem exists_tile (A B : Nat → Ink K) (m n : Nat) (x : Tile K) : ∃ z, Wrap A B m n x z := by
  obtain ⟨y,h⟩ := Front.exists_tile A x m
  obtain ⟨z,k⟩ := Back.exists_tile B y n
  exact ⟨z,y,h,k⟩

theorem unique (p : Wrap A B m n x y) (q : Wrap A B m n x z) : y = z := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,c,d⟩ := q
  cases a.unique c
  exact b.unique d

theorem wall (p : Wrap A B m n x z) : z.wall = x.wall := by
  obtain ⟨_,a,b⟩ := p
  have h := b.ends.1.trans a.ends.1
  have k := b.ends.2.trans a.ends.2
  rcases x with ⟨⟨w,t,r⟩,x⟩
  rcases z with ⟨⟨u,m,n⟩,z⟩
  change (⟨u,m⟩ : Piece (paths E)) = ⟨w,t⟩ at h
  cases h
  cases k
  rfl

theorem seamless (p : Wrap A B m n x z) (h : Seamless x) : Seamless z := by
  obtain ⟨y,a,b⟩ := p
  have q : Seamless y := by
    cases a with
    | zero => exact h
    | add _ r => exact keeps_right (widths E) r h
  cases b with
  | zero => exact q
  | add _ r => exact keeps_left (widths E) r q

theorem branches (p : Wrap A B m n x z) : number (widths E) z = number (widths E) x := by
  obtain ⟨y,a,b⟩ := p
  have q : number (widths E) y = number (widths E) x := by
    cases a with
    | zero => rfl
    | add r h => rw [number_add _ h,r.facts.2.free,Nat.zero_add]
  cases b with
  | zero => exact q
  | add r h => rw [number_add _ h,r.facts.2.free,Nat.add_zero,q]

theorem code (p : Wrap A B m n x z) (r : Constant (widths E) x t) :
    Constant (widths E) z (silent m ++ t ++ silent n) := by
  obtain ⟨y,a,b⟩ := p
  have q : Constant (widths E) y (silent m ++ t) := by
    cases a with
    | zero => exact r
    | add s h => exact Constant.prepend h s.facts.2 r
  cases b with
  | zero => simpa only [silent,List.replicate_zero,List.append_nil] using q
  | add s h => exact Constant.append h q s.facts.2

end Wrap

end Ribbon

end
end WeakUnits.Cells.Plane
