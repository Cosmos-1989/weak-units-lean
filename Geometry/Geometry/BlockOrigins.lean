module
public import Geometry.UniversalRankMaps

@[expose] public section

/-! # The monotone assignment of each finer block to its unique origin -/

namespace WeakUnits.Geometry.Subdivision.Universal.Volumes
open CategoryTheory Labelled Rewriting Rewriting.FreeTower FreeTower.VolumeLabels
open Rewriting.Marked Rewriting.Marked.Register Occurrence
open Theta Collapse WeakUnits.Interval WeakUnits.Interval.Stack Strict3 Cube
noncomputable section

variable {X : FreeTower} {x : X.Arrow₃} {p q r : All X x}

variable {e : (plan p).Refines (plan q)} {d : Roads p q e} (w : Restricts p q e d)
    (i : Place (plan p).shape) (j : Place (plan q).shape) (h : Visits e.map i j)

include w in
theorem ordered_fibres (u v : tags q j) (b : ranks q j u ≤ ranks q j v) :
    ranks p i (within e i j h u) ≤ ranks p i (within e i j h v) := by
  let k := (ranks p i (within e i j h v)).val
  have hk : k + 1 ≤ ((readCell p.data).columns i).n := (ranks p i (within e i j h v)).isLt
  have l := (w i j h _ hk v).mpr (Nat.lt_succ_self k)
  exact Nat.le_of_lt_succ ((w i j h _ hk u).mp (lt_of_le_of_lt (Fin.le_def.mp b) l))

abbrev Blocks (p : All X x) (i : Place (plan p).shape) :=
  Fin ((readCell p.data).columns i).n

/-- A block of the finer slot is contained in a unique coarse block.
The intermediate choices below disappear by monotonicity on fibres. -/
def origin (d : Roads p q e) (w : Restricts p q e d) (i : Place (plan p).shape)
    (j : Place (plan q).shape) (h : Visits e.map i j) : Blocks q j →o Blocks p i where
  toFun t := ranks p i (within e i j h (ranks_onto q j t).choose)
  monotone' := by
    intro s t g
    apply ordered_fibres w i j h
    rwa [(ranks_onto q j s).choose_spec,(ranks_onto q j t).choose_spec]

theorem origin_at (z : tags q j) :
    origin d w i j h (ranks q j z) = ranks p i (within e i j h z) := by
  have s := (ranks_onto q j (ranks q j z)).choose_spec
  exact le_antisymm (ordered_fibres w i j h _ _ s.le) (ordered_fibres w i j h _ _ s.ge)

theorem origin_unique (f : Blocks q j → Blocks p i)
    (v : ∀ z, f (ranks q j z) = ranks p i (within e i j h z)) : f = origin d w i j h := by
  funext t
  obtain ⟨z,rfl⟩ := ranks_onto q j t
  exact (v z).trans (origin_at w i j h z).symm

theorem origin_cut (t : Blocks q j) (k : ℕ) (hk : k ≤ ((readCell p.data).columns i).n) :
    (origin d w i j h t).val < k ↔ t.val < (d i j h).atV k hk := by
  obtain ⟨z,rfl⟩ := ranks_onto q j t
  rw [origin_at]
  exact (w i j h k hk z).symm

end
end WeakUnits.Geometry.Subdivision.Universal.Volumes
