module
public import WeakUnits.DivisionCoordinates

@[expose] public section

/-! # The labelled flag of a division remembers products under every refinement -/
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

namespace Division
variable (d : Division x)

theorem empty (i) : d.interval i i = blank := by
  rw [interval,dite_eq_right (fun p => Nat.lt_irrefl _ p.2.2)]

def cuts : CutChain x (area x) where
  mark := d.drawn
  first := d.hit 0 (Nat.zero_le _)
  last := ⟨_,_,d.top⟩
  bound := d.index_bound
  middle := by
    have t : 1 < d.shape.outer.len := d.size
    exact ⟨_,d.hit 1 (Nat.le_of_lt t),level_strict d.labels (a := Nat.zero_le _) Nat.zero_lt_one,
      Nat.lt_of_lt_of_eq (level_strict d.labels t) d.top⟩
  part := d.interval
  same _ := d.empty _
  full := by
    rw [← d.top]
    exact (d.piece d.shape.positive (Nat.le_refl _)).trans (congrArg cell d.value)
  term := by
    rintro _ _ ⟨i,h,rfl⟩ ⟨j,k,rfl⟩ l
    exact ⟨_,d.piece (reflect_level _ l) k⟩
  glue := by
    intro i j k a b c p q
    rcases Nat.eq_or_lt_of_le p with rfl|p
    · rw [d.empty]; rfl
    rcases Nat.eq_or_lt_of_le q with rfl|q
    · rw [d.empty,Stage.right]
    obtain ⟨i,h,rfl⟩ := a
    obtain ⟨j,l,rfl⟩ := b
    obtain ⟨k,m,rfl⟩ := c
    exact d.together (reflect_level _ p) (reflect_level _ q) m

theorem reads (h : i < j) (k : j ≤ d.shape.outer.len) :
    d.cuts.part (d.idx i (Nat.le_trans (Nat.le_of_lt h) k)) (d.idx j k) =
      cell (portion d.labels h k) :=
  d.piece h k

theorem inclusion {d e : Division x} (p : le d e) : CutChain.Includes d.cuts e.cuts := by
  obtain ⟨g⟩ := p
  refine ⟨fun h => g.shows h,?_⟩
  rintro _ _ ⟨i,h,rfl⟩ ⟨j,k,rfl⟩ l
  have t := reflect_level _ l
  refine (d.reads t k).trans ((congrArg cell (g.blocks t k)).trans ?_)
  rw [g.coordinate,g.coordinate]
  exact (e.reads _ _).symm

end Division

end Panel

end
end WeakUnits.Cells.Plane
