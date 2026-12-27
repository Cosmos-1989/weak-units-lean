module
public import WeakUnits.SlidingCone

@[expose] public section

/-! # The first window retains precisely the original cuts with substituted labels -/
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

namespace CutChain
variable {a b c : CutChain x n}
variable (a : CutChain x n) (s : Slide f x)

open Classical in
def initial (i : Nat) := if a.shifted s i then 2*i else 2*i+1

theorem lower (i : Nat) : 2*i ≤ a.initial s i := by unfold initial; split <;> omega
theorem upper (i : Nat) : a.initial s i ≤ 2*i+1 := by unfold initial; split <;> omega

theorem increases (h : i < j) : a.initial s i < a.initial s j := by
  have := a.upper s i
  have := a.lower s j
  omega

theorem atStart (p : a.mark i) : a.selected s (.point n) (a.initial s i) := by
  unfold initial
  split
  · rename_i h
    exact a.even_sel s _ p h (Nat.lt_succ_of_le (a.bound p))
  rename_i h
  exact a.odd_sel s _ p (.inl h)

theorem toStart (p : a.selected s (.point n) i) : a.initial s (i/2) = i := by
  rcases p with ⟨p,⟨e,h,_⟩|⟨e,h|h⟩⟩
  · rw [initial,ite_eq_left h]
    omega
  · rw [initial,ite_eq_right h]
    omega
  change n+1 ≤ i/2 at h
  have := a.bound p
  omega

theorem initialAt (p : a.mark i) (q : a.mark j) (h : i ≤ j) :
    a.intervalAt s (a.initial s i) (a.initial s j) = a.old (f := f) i j := by
  have d (r : Nat) : a.initial s r / 2 = r := by
    have := a.lower s r
    have := a.upper s r
    omega
  rw [intervalAt,d,d]
  by_cases u : a.shifted s i
  · rw [initial,ite_eq_left u,ite_eq_left (show 2*i%2 = 0 by omega)]
    by_cases t : a.shifted s j
    · rw [initial,ite_eq_left t,ite_eq_left (show 2*j%2 = 0 by omega)]
    have e : s.head (a.rest j) = blank := Classical.byContradiction t
    rw [initial,ite_eq_right t,ite_eq_right (show (2*j+1)%2 ≠ 0 by omega),cross,e,Stage.right]
  rw [initial,ite_eq_right u,ite_eq_right (show (2*i+1)%2 ≠ 0 by omega)]
  exact (a.fixed s p q h u).2

def atStartIndex : Arrow n (2*n+1) where
  atV i _ := a.initial s i
  bound i h := by have := a.upper s i; omega
  mono _ _ _ _ h := by
    rcases Nat.eq_or_lt_of_le h with rfl|t
    · exact Nat.le_refl _
    exact Nat.le_of_lt (a.increases s t)

end CutChain

end Panel

end
end WeakUnits.Cells.Plane
