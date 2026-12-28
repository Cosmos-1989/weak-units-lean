module
public import Geometry.BlockOrigins
public import Mathlib.Data.Fintype.Sets

@[expose] public section

/-! # Delete empty parts and count the finer blocks below a prescribed cut -/

namespace WeakUnits.Geometry.Subdivision.Universal.Volumes
open CategoryTheory Labelled Rewriting Rewriting.FreeTower FreeTower.VolumeLabels
open Rewriting.Marked Rewriting.Marked.Register Occurrence
open Theta Collapse WeakUnits.Interval WeakUnits.Interval.Stack Strict3 Cube
noncomputable section

variable {X : FreeTower} {x : X.Arrow₃} {p q r : All X x}

variable {e : (plan p).Refines (plan q)} {d : Roads p q e} (w : Restricts p q e d)
    (i : Place (plan p).shape) (j : Place (plan q).shape) (h : Visits e.map i j)

abbrev Survivors (e : (plan p).Refines (plan q)) (i : Place (plan p).shape)
    (j : Place (plan q).shape) (h : Visits e.map i j) :=
  {t : Blocks p i // ∃ z : tags q j, ranks p i (within e i j h z) = t}

theorem survived (t : Blocks p i) :
    t ∈ Set.range (origin d w i j h) ↔
      ∃ z : tags q j, ranks p i (within e i j h z) = t := by
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨z,rfl⟩ := ranks_onto q j k
    exact ⟨z,(origin_at w i j h z).symm⟩
  rintro ⟨z,rfl⟩
  exact ⟨_,origin_at w i j h z⟩

def forget : Blocks q j →o Survivors e i j h where
  toFun t := ⟨origin d w i j h t,(survived w i j h _).mp ⟨t,rfl⟩⟩
  monotone' := fun _ _ b => (origin d w i j h).monotone b

theorem forget_onto : Function.Surjective (forget w i j h) := by
  rintro ⟨t,z,rfl⟩
  exact ⟨_,Subtype.ext (origin_at w i j h z)⟩

theorem forget_eq (s t : Blocks q j) :
    forget w i j h s = forget w i j h t ↔
      origin d w i j h s = origin d w i j h t :=
  ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

def below (k : ℕ) (hk : k ≤ ((readCell p.data).columns i).n) :
    {t : Blocks q j // (origin d w i j h t).val < k} ≃ Fin ((d i j h).atV k hk) where
  toFun t := ⟨t.val.val,(origin_cut w i j h _ _ hk).mp t.property⟩
  invFun s := ⟨⟨s.val,lt_of_lt_of_le s.isLt ((d i j h).bound k hk)⟩,
    (origin_cut w i j h _ _ hk).mpr s.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_below (k : ℕ) (hk : k ≤ ((readCell p.data).columns i).n) :
    Fintype.card {t : Blocks q j // (origin d w i j h t).val < k} =
      (d i j h).atV k hk :=
  (Fintype.card_congr (below w i j h k hk)).trans (Fintype.card_fin _)

end
end WeakUnits.Geometry.Subdivision.Universal.Volumes
