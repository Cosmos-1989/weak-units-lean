module
public import WeakUnits.WindowRefinements

@[expose] public section

/-! # The final flag has a common two-factor coarsening -/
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

def endpoint (n i : Nat) := i = 0 ∨ i = 1 ∨ i = 2*n+1

theorem atEndpoint (t : endpoint n i) : a.selected s (.both 0) i := by
  rcases t with rfl|rfl|rfl
  · exact a.sel_zero s _
  · exact a.odd_sel s (.both 0) a.first (.inr (Nat.le_refl _))
  exact a.sel_last s _

def cone : CutChain (f.act x) (2*n+1) where
  mark := endpoint n
  first := .inl rfl
  last := .inr (.inr rfl)
  bound := fun h => a.sel_bound s _ (a.atEndpoint s h)
  middle := ⟨1,.inr (.inl rfl),Nat.zero_lt_one,by have := a.pos; omega⟩
  part := a.intervalAt s
  same h := a.equalAt s (a.atEndpoint s h)
  full := a.totalAt s
  term h t l := (a.prism s (.both 0)).term (a.atEndpoint s h) (a.atEndpoint s t) l
  glue p q u l r := a.glueAt s (a.atEndpoint s p) (a.atEndpoint s q) (a.atEndpoint s u) l r

theorem firstAt : a.intervalAt s 0 1 = s.head (cell x) := by
  change mul (mapped f (a.part 0 0)) (s.head (a.part 0 n)) = _
  rw [a.same a.first,a.full]
  rfl

theorem lastAt : a.intervalAt s 1 (2*n+1) = s.move (cell x) blank := by
  change s.move (a.part 0 ((2*n+1)/2)) (a.part ((2*n+1)/2) n) = _
  rw [show (2*n+1)/2 = n by omega,a.full,a.same a.last]

theorem common (b : CutChain x n) : Includes (a.cone s) (b.prism s (.both 0)) := by
  refine ⟨fun p => b.atEndpoint s p,?_⟩
  intro i j hi hj h
  change a.intervalAt s i j = b.intervalAt s i j
  rcases (show endpoint n i from hi) with rfl|rfl|rfl <;>
    rcases (show endpoint n j from hj) with rfl|rfl|rfl
  all_goals first | omega | rw [a.firstAt,b.firstAt] | rw [a.lastAt,b.lastAt] | rw [a.totalAt,b.totalAt]

end CutChain

end Panel

end
end WeakUnits.Cells.Plane
