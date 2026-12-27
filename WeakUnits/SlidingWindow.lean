module
public import WeakUnits.CutSuffixes

@[expose] public section

/-! # The intermediate flags in a displacement of cuts -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

variable {f : Subst G K}

/-- Old positions below `upper`, new positions from `lower`.
    The two ranges can overlap in one mark. -/
structure Window where
  upper : Nat
  lower : Nat
  start : 0 < upper
  cover : lower ≤ upper
  overlap : upper ≤ lower + 1

def Window.point (i : Nat) : Window :=
  ⟨i+1,i+1,Nat.zero_lt_succ _,Nat.le_refl _,Nat.le_succ _⟩

def Window.both (i : Nat) : Window :=
  ⟨i+1,i,Nat.zero_lt_succ _,Nat.le_succ _,Nat.le_refl _⟩


namespace CutChain
variable {a b c : CutChain x n}
variable (a : CutChain x n) (s : Slide f x)

variable (w : Window)

def selected (r : Nat) : Prop :=
  a.mark (r/2) ∧ ((r%2 = 0 ∧ a.shifted s (r/2) ∧ r/2 < w.upper) ∨
    (r%2 = 1 ∧ (¬ a.shifted s (r/2) ∨ w.lower ≤ r/2)))

theorem even_sel (h : a.mark i) (u : a.shifted s i) (v : i < w.upper) :
    a.selected s w (2*i) := by
  unfold selected
  rw [show 2*i/2 = i by omega]
  exact ⟨h,.inl ⟨by omega,u,v⟩⟩

theorem odd_sel (h : a.mark i) (u : ¬ a.shifted s i ∨ w.lower ≤ i) :
    a.selected s w (2*i+1) := by
  unfold selected
  rw [show (2*i+1)/2 = i by omega]
  exact ⟨h,.inr ⟨by omega,u⟩⟩

theorem sel_zero : a.selected s w 0 :=
  a.even_sel s w a.first (a.starts s) w.start

theorem sel_last : a.selected s w (2*n+1) :=
  a.odd_sel s w a.last (.inl (a.stops s))

theorem sel_bound (h : a.selected s w i) : i ≤ 2*n+1 := by
  have := a.bound h.1
  omega

theorem sel_middle : ∃ i, a.selected s w i ∧ 0 < i ∧ i < 2*n+1 := by
  obtain ⟨i,p,q,r⟩ := a.middle
  by_cases t : a.shifted s i
  · rcases Nat.lt_or_ge i w.upper with u|u
    · exact ⟨_,a.even_sel s w p t u,by omega,by omega⟩
    exact ⟨_,a.odd_sel s w p (.inr (Nat.le_trans w.cover u)),by omega,by omega⟩
  exact ⟨_,a.odd_sel s w p (.inl t),by omega,by omega⟩

theorem ordered (p : a.selected s w i) (q : a.selected s w j) (h : i ≤ j)
    (v : i%2 ≠ 0) (u : j%2 = 0) : False := by
  rcases q.2 with ⟨_,q',t⟩|⟨u',_⟩
  · rcases p.2 with ⟨h',_⟩|⟨_,p'|p'⟩
    · contradiction
    · exact (a.fixed s p.1 q.1 (by omega) p').1 q'
    have := w.overlap
    omega
  omega

end CutChain

end Panel

end
end WeakUnits.Cells.Plane
