module
public import WeakUnits.BasedProducts
public import WeakUnits.SlotRankLaws
public import WeakUnits.FreeBlockMaps

@[expose] public section

/-! # The event order and its actual block positions for an arbitrary free tower -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Interval.Stack Strict3 Cube CutMaps Cutting Join
open Join.Nerves (comparison induced typeOf)
open Pasting (HEquiv KanTest)
open Pasting.Fillers (Acyclic)

namespace VolumeLabels
open Strict3.Presentation
open Marked.Register
variable {X} {x : X.Arrow₃}

theorem schedule (x : X.Arrow₃) :
    Occurrences.Schedule (X.read₃ x).principal :=
  Occurrences.schedule _

/-- Identity on a lower-dimensional cell is detected by the empty
poset of occurrences, independently of any chosen path. -/
theorem empty_iff (x : X.Arrow₃) :
    (¬ X.genuine₃ x) ↔ ∀ _ : Event (X.read₃ x).principal.val, False := by
  have l : X.genuine₃ x ↔ (X.read₃ x).principal.val.count ≠ 0 := X.old₃ x
  rw [l,← (schedule x).idle]
  have g := genuine (X.read₃ x).principal
  exact ⟨fun w => Classical.byContradiction fun h => w (Nat.ne_of_gt (g.mp h)),
    fun b h => (g.mpr (Nat.pos_of_ne_zero h)) b⟩

theorem partitions_at (p : Fibre X.nerve₃ x) :
    (X.partitions₃ x).to p =
      (spaceAssembly (X.read₃ x).principal.val).partitioned
        (attached₃ (volume (C := stageTwo X.newPos) X.newAdm))
        ⟨(readCell p).base,(readCell p).columns⟩ :=
  Computad.SpatialFibre.partitions_at (X.interpret₃ p)

variable (p q : Fibre X.nerve₃ x)
abbrev position (i : Place (readCell p).base.shape)
    (z : Event ((readCell p).base.label.tile i)) :=
  rank (read (readCell p).base) (readCell p).columns i z

theorem onto (i : Place (readCell p).base.shape) : Function.Surjective (position p i) :=
  rank_onto _ _ _

theorem monotone (i : Place (readCell p).base.shape)
    (z w : Event ((readCell p).base.label.tile i))
    (h : Marked.Register.order _ z w) : (position p i z).val ≤ (position p i w).val :=
  rank_weak _ _ _ _ _ h

theorem at_cut (i : Place (readCell p).base.shape)
    (z : Event ((readCell p).base.label.tile i)) (k : Nat) (hk : k ≤ ((readCell p).columns i).n) :
    (((readCell p).columns i).pair (attached₃ (volume (C := stageTwo X.newPos) X.newAdm)) k hk).mark z =
      true ↔ (position p i z).val < k :=
  slot_cut (read (readCell p).base) (readCell p).columns i z k hk

end VolumeLabels

end FreeTower

end
end WeakUnits.Rewriting
