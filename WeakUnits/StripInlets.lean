module
public import WeakUnits.OutsideBranch
public import WeakUnits.PeelProducts

@[expose] public section

/-! # Detaching the inlet sheets of a word beside the distinguished branch -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

open Paths Paths.Shield
namespace Adjoin
variable (R : Amount G) {a : (paths E).Ends} {l r t : Tile G}

theorem peel_wrap {A B : Nat → Ink K} (p : Wrap A B m n x z) (h : 0 < m) :
    ∃ p : Peel.Pair K, Vt p.front p.back z := by
  obtain ⟨y,b,c⟩ := p
  cases b with
  | zero => exact (Nat.lt_irrefl _ h).elim
  | add s e =>
    cases c with
    | zero => exact ⟨⟨_,_⟩,e⟩
    | add t d =>
      obtain ⟨_,_,k⟩ := v_assoc e d
      exact ⟨⟨_,_⟩,k⟩

theorem peel_letter (g : G a) (h : 0 < R.inlet ⟨a,g⟩) :
    ∃ p : Peel.Pair (Adjoin G), Peel.Valid (pad R) (Tile.symbol g) p :=
  peel_wrap (made R g) h

open Classical in
def detach (g : G a) : Peel.Pair (Adjoin G) :=
  if h : 0 < R.inlet ⟨a,g⟩ then (peel_letter R g h).choose
  else ⟨Tile.symbol (old g),Tile.symbol (old g)⟩

def peeling : Peel.Data (pad R) where
  scope := Plain R
  restrict := Plain.down
  base := detach R
  initial := by
    intro w g h
    have e := h ⟨w,g⟩ (Present.singleton _)
    rw [detach,dite_eq_left e]
    exact (peel_letter R g e).choose_spec

abbrev inlet (t : Tile G) := ((peeling R).split t).front
abbrev later (t : Tile G) := ((peeling R).split t).back

theorem peeled (p : Plain R t) : Vt (inlet R t) (later R t) ((pad R).act t) :=
  (peeling R).valid p

theorem alongside (h : H l r t) (p : Plain R t) :
    H (inlet R l) (inlet R r) (inlet R t) ∧ H (later R l) (later R r) (later R t) :=
  (peeling R).horizontal h p

theorem beyond (h : Vt l r t) (p : Plain R t) :
    inlet R t = inlet R l ∧ Vt (later R l) ((pad R).act r) (later R t) :=
  (peeling R).vertical h p

end Adjoin

end Ribbon

end
end WeakUnits.Cells.Plane
