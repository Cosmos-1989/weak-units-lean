module
public import WeakUnits.InternalTopFactors
public import WeakUnits.StrictIdentityCells

@[expose] public section

/-! # Internal identity three-cells are exactly the cells carried by the lower skeleton -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Theta.Strings Theta.Collapse.Wreath
open Rewriting (Axis)
variable {a b c : (cells 3 3).obj P.T}

open Rewriting (Cell3)

theorem old_count (a : (cells 3 3).obj P.T) :
    Old 3 P.k a ↔ (P.top a).val.count = 0 := by
  have h := P.volume_positive a
  rw [genuine,Nat.pos_iff_ne_zero] at h
  exact Classical.not_not.symm.trans ((not_congr h).trans Classical.not_not)

theorem count_sequence (h : axis₂ 0 P.T a b c) :
    (P.top c).val.count = (P.top a).val.count + (P.top b).val.count := by
  obtain ⟨e,w⟩ := P.sequence h
  exact (congrArg Cell3.count w.symm).trans (Cell3.count_seq e)

theorem zero_identity (x : (cells 3 2).obj P.T) :
    (P.top (topIdentity 2 P.T x)).val.count = 0 := by
  have g := third_left P.T (topIdentity 2 P.T x)
  rw [side_identity] at g
  exact Nat.add_right_cancel ((P.count_sequence g).symm.trans
    (Nat.zero_add (P.top (topIdentity 2 P.T x)).val.count).symm)

theorem old_identity (a : (cells 3 3).obj P.T) :
    Old 3 P.k a ↔ a = topIdentity 2 P.T (side 3 2 false P.T a) := by
  rw [P.old_count]
  let b := topIdentity 2 P.T (side 3 2 false P.T a)
  have t := (P.sides a b false false).mp (side_identity 2 P.T _ false).symm
  have e : (P.top a).val.src = (P.top b).val.src := t.2
  have g : (P.top b).val.count = 0 := P.zero_identity _
  refine ⟨fun h => (P.same_volume a b).mpr ⟨t.1,?_⟩,fun h => ?_⟩
  · exact ((Cell3.zero_iff _).mp h).trans ((congrArg Cell3.id e).trans
      ((Cell3.zero_iff _).mp g).symm)
  · exact (congrArg (fun v => (P.top v).val.count) h).trans g

theorem lower_iff_identity (a : (cells 3 3).obj P.T) :
    Old 3 P.k a ↔ ∃ x, topIdentity 2 P.T x = a :=
  ⟨fun h => ⟨_,((P.old_identity a).mp h).symm⟩,by
    rintro ⟨x,rfl⟩
    exact (P.old_count _).mpr (P.zero_identity x)⟩

theorem height_three (a : (cells 3 3).obj P.T) :
    (description 3).HasDimension (P.volume a) 3 ↔ ¬ Old 3 P.k a := by
  refine ⟨fun h k => ?_,P.volume_dimension a⟩
  have v := (P.dimension _ 3).mp h
  rw [P.enter_volume] at v
  obtain ⟨y,u⟩ := P.partitions.lower₃ _ (fun e => (P.genuine_volume a).mp e k)
  rw [← u] at v
  by_cases l : P.partitions.genuine₂ y
  · rw [P.partitions.deg₂ y l] at v
    cases v
  obtain ⟨x,t⟩ := P.partitions.lower₂ _ l
  rw [← t] at v
  by_cases m : P.partitions.genuine₁ x
  · rw [P.partitions.deg₁ x m] at v
    cases v
  obtain ⟨i,w⟩ := P.partitions.lower₁ _ m
  rw [← w,P.partitions.deg₀] at v
  cases v

end
end WeakUnits.StrictTower.Globes.Internal.Computad
