module
public import WeakUnits.WeaveProjection

@[expose] public section

/-! # The event order of a lower product is a disjoint union -/
namespace WeakUnits.Rewriting
open Orders Histories Marked
variable {P : Rules} {Z : Three P} {I J : Type} {d : Axis}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}
    {u : Script Z (I ⊕ J)}

def sumOrder (R : I → I → Prop) (S : J → J → Prop) : I ⊕ J → I ⊕ J → Prop
  | .inl i, .inl j => R i j
  | .inr i, .inr j => S i j
  | _, _ => False

theorem Weave.projections (m : Weave d x y p q u) :
    ((labels p).map Sum.inl).Sublist (labels u) ∧
      ((labels q).map Sum.inr).Sublist (labels u) := by
  induction m with
  | nil => exact ⟨.slnil,.slnil⟩
  | left _ _ _ _ ih => exact ⟨ih.1.cons_cons _,ih.2.cons _⟩
  | right _ _ _ _ ih => exact ⟨ih.1.cons _,ih.2.cons_cons _⟩

variable [DecidableEq I] [DecidableEq J]

theorem orders_under {l : List I} {k : List J} {f : I → J}
    (a : Enumerates l) (b : k.Nodup) (h : (l.map f).Sublist k) (i j : I) :
    k.idxOf (f i) < k.idxOf (f j) ↔ l.idxOf i < l.idxOf j := by
  have t := List.pairwise_map.mp ((increasing_positions b).sublist h)
  have s (u v : I) (g : l.idxOf u < l.idxOf v) : k.idxOf (f u) < k.idxOf (f v) := by
    have n := List.idxOf_lt_length_iff.mpr (a.2 u)
    have m := List.idxOf_lt_length_iff.mpr (a.2 v)
    have w := List.pairwise_iff_getElem.mp t _ _ n m g
    rw [List.getElem_idxOf n,List.getElem_idxOf m] at w
    exact w
  refine ⟨?_,s _ _⟩
  intro m
  by_cases n : l.idxOf j < l.idxOf i
  · exact False.elim (Nat.lt_asymm m (s _ _ n))
  apply Nat.lt_of_le_of_ne (Nat.le_of_not_gt n)
  intro e
  obtain rfl := index_injective (a.2 i) (a.2 j) e
  exact Nat.lt_irrefl _ m

def Marked.before (p : Script Z I) : I → I → Prop := Common (order (s := p))

theorem Marked.before_iff (p : Script Z I) (i j : I) :
    before p i j ↔ ∀ t, Reach p t → (labels t).idxOf i < (labels t).idxOf j :=
  ⟨fun h t r => h ⟨t,r⟩,fun h t => h _ t.property⟩

theorem map_before {f : I → J} (m : Enumerates (labels p))
    (n : Enumerates (labels q))
    (proj : ∀ v, Reach q v → ∃ s, Reach p s ∧ ((labels s).map f).Sublist (labels v))
    (lift : ∀ s, Reach p s → ∃ v, Reach q v ∧ ((labels s).map f).Sublist (labels v))
    (i j : I) : before q (f i) (f j) ↔ before p i j := by
  rw [before_iff,before_iff]
  constructor
  · intro h s a
    obtain ⟨v,r,k⟩ := lift s a
    exact (orders_under (m.transfer a.perm) (r.perm.nodup n.1) k i j).mp (h v r)
  intro h v a
  obtain ⟨s,r,k⟩ := proj v a
  exact (orders_under (m.transfer r.perm) (a.perm.nodup n.1) k i j).mpr (h s r)

theorem Marked.no_back {u' : Script Z I} {s t : List I} {a b : I} (nd : (labels p).Nodup)
    (r : Reach p u') (e : labels u' = s ++ t) (m : a ∈ s) (n : b ∈ t) :
    ¬ before p b a := by
  have h := (before_iff p b a).mp
  have k := increasing_positions (r.perm.nodup nd)
  intro g
  have w := h g _ r
  rw [e] at k w
  exact Nat.lt_asymm ((List.pairwise_append.mp k).2.2 a m b n) w

theorem product_order (e : d.Fits x y) (r : Run3 x (plain p) x') (s : Run3 y (plain q) y')
    (m : Enumerates (labels p)) (n : Enumerates (labels q)) :
    before (d.packed y x' p q) = sumOrder (before p) (before q) := by
  have en : Enumerates (labels (d.packed y x' p q)) := by rw [Axis.labels_packed]; exact m.sum n
  funext i j
  apply propext
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply map_before m en _ _ i j
      · intro v a
        obtain ⟨l,_,t,_,w⟩ := (Weave.histories e r s).mp a
        exact ⟨l,t,w.projections.1⟩
      intro l a
      exact ⟨_,e.packed r s a (.refl _),(Weave.packed d (a.forget.preserves r) s).projections.1⟩
    | inr j =>
      apply iff_false_intro
      have k := Weave.reverse_order e r s
      exact no_back en.1 k (by rw [labels_append,Slot.labels_named,Slot.labels_named])
        (List.mem_map.mpr ⟨j,n.2 j,rfl⟩) (List.mem_map.mpr ⟨i,m.2 i,rfl⟩)
  | inr i =>
    cases j with
    | inl j =>
      apply iff_false_intro
      exact no_back en.1 (.refl _) (Axis.labels_packed _ _ _ _ _)
        (List.mem_map.mpr ⟨j,m.2 j,rfl⟩) (List.mem_map.mpr ⟨i,n.2 i,rfl⟩)
    | inr j =>
      apply map_before n en _ _ i j
      · intro v a
        obtain ⟨_,l,_,t,w⟩ := (Weave.histories e r s).mp a
        exact ⟨l,t,w.projections.2⟩
      intro l a
      exact ⟨_,e.packed r s (.refl _) a,(Weave.packed d r (a.forget.preserves s)).projections.2⟩

end WeakUnits.Rewriting
