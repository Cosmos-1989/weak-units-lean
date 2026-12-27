module
public import WeakUnits.SlidingIntervals

@[expose] public section

/-! # Displacement is natural under every coarsening and every enlargement of the window -/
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

structure Window.Sub (w v : Window) : Prop where
  upper : w.upper ≤ v.upper
  lower : v.lower ≤ w.lower

theorem Window.to_both (i : Nat) : Sub (point i) (both i) :=
  ⟨Nat.le_refl _,Nat.le_succ _⟩

theorem Window.next (i : Nat) : Sub (point i) (both (i+1)) :=
  ⟨Nat.le_succ _,Nat.le_refl _⟩


namespace CutChain
variable {a b c : CutChain x n}

namespace Includes
variable (p : Includes a b) (s : Slide f x) {w v : Window}
include p

theorem interval (u : a.mark i) (t : a.mark j) (h : i ≤ j) : a.part i j = b.part i j := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · rw [a.same u,b.same (p.mark u)]
  exact p.agree u t h

theorem tail_eq (u : a.mark i) : a.rest i = b.rest i :=
  p.interval u a.last (a.bound u)

theorem selected (q : Window.Sub w v) (u : a.selected s w i) : b.selected s v i := by
  have e : a.shifted s (i/2) = b.shifted s (i/2) := by
    unfold shifted
    rw [p.tail_eq u.1]
  refine ⟨p.mark u.1,?_⟩
  rw [← e]
  rcases u.2 with ⟨i,h,l⟩|⟨i,h⟩
  · exact .inl ⟨i,h,Nat.lt_of_lt_of_le l q.upper⟩
  exact .inr ⟨i,h.imp_right (Nat.le_trans q.lower)⟩

theorem prism (q : Window.Sub w v) : Includes (a.prism s w) (b.prism s v) := by
  refine ⟨fun u => p.selected s q u,?_⟩
  intro i j u t h
  change a.selected s w i at u
  change a.selected s w j at t
  change a.intervalAt s i j = b.intervalAt s i j
  unfold intervalAt cross old moved
  rw [p.interval u.1 t.1 (by omega),p.tail_eq t.1]

end Includes

end CutChain

end Panel

end
end WeakUnits.Cells.Plane
