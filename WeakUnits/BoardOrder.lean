module
public import WeakUnits.BoardProduct

@[expose] public section

/-! # The horizontal disjoint-union theorem for planar occurrences -/
namespace WeakUnits.Rewriting
open Line
variable {P : Rules} {E : Type} {d : E → Tile P} {p : List E}
    {R : E → E → Prop}

theorem flow_le (tr : ∀ a b c, R a b → R b c → R a c)
    (h : ∀ i, (slice d p i).Pairwise R) : ∀ a b, flow d p a b → R a b := by
  have t : ∀ a b, Planar.sliceWire (slice d p) a b → R a b := by
    rintro _ _ ⟨i,k,u,v⟩
    obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp u
    obtain ⟨m,rfl⟩ := List.getElem?_eq_some_iff.mp v
    exact List.pairwise_iff_getElem.mp (h i) k (k+1) l m (Nat.lt_succ_self _)
  intro a b e
  induction e with
  | single e => exact t _ _ e
  | tail _ e ih => exact tr _ _ _ ih (t _ _ e)

namespace Board
variable (A B : Board P)

theorem slice_left (i) (h : i < mass A.input) :
    slice (A.tiles B) (sumList A.order B.order) i = (slice A.tile A.order i).map Sum.inl := by
  have z : B.order.filter (onGap (A.tiles B) i ∘ Sum.inr) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b _ e
    have l := ((onGap_true _ _ _).mp e).1
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) l) h
  rw [sumList,slice_append,slice,slice,List.filter_map,List.filter_map,z]
  exact List.append_nil _

theorem slice_right (i) :
    slice (A.tiles B) (sumList A.order B.order) (mass A.input + i) =
      (slice B.tile B.order i).map Sum.inr := by
  have z : A.order.filter (onGap (A.tiles B) (mass A.input+i) ∘ Sum.inl) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a t e
    have l : mass A.input+i < (A.tile a).right := ((onGap_true _ _ _).mp e).2
    exact Nat.not_lt_of_ge (Nat.le_trans (A.plot.inside t) (Nat.le_add_right _ _)) l
  rw [sumList,slice_append,slice,slice,List.filter_map,List.filter_map,z,List.map_nil,List.nil_append]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro b _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,onGap_true,tiles,Sum.elim_inr,Tile.covers,Tile.moveRight,Tile.right]
  omega

theorem tr : ∀ a b c, A.rel a b → A.rel b c → A.rel a c :=
  fun _ _ _ => Relation.TransGen.trans

theorem tensor_order : (A.tensor B).rel = sumOrder A.rel B.rel := by
  have t : ∀ a b c, sumOrder A.rel B.rel a b → sumOrder A.rel B.rel b c →
      sumOrder A.rel B.rel a c := by
    rintro (a|a) (b|b) (c|c) <;> first | exact A.tr _ _ _ | exact B.tr _ _ _ | exact nofun | skip
    all_goals simp [sumOrder]
  have u : ∀ i, (slice (A.tiles B) (sumList A.order B.order) i).Pairwise (sumOrder A.rel B.rel) := by
    intro i
    by_cases h : i < mass A.input
    · rw [slice_left A B i h]
      exact List.pairwise_map.mpr (flow_slice _ _ _)
    rw [← Nat.add_sub_of_le (Nat.le_of_not_gt h),slice_right]
    exact List.pairwise_map.mpr (flow_slice _ _ _)
  have left : ∀ x y, A.rel x y → (A.tensor B).rel (.inl x) (.inl y) := by
    refine flow_le (d := A.tile) (p := A.order)
      (R := fun x y => (A.tensor B).rel (.inl x) (.inl y)) (fun _ _ _ => Relation.TransGen.trans) ?_
    intro i
    by_cases h : i < mass A.input
    · apply (List.pairwise_map (f := Sum.inl) (R := (A.tensor B).rel)).mp
      rw [← A.slice_left B i h]
      exact flow_slice _ _ _
    have z : slice A.tile A.order i = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a k e
      exact h (Nat.lt_of_lt_of_le ((onGap_true _ _ _).mp e).2 (A.plot.inside k))
    rw [z]; exact .nil
  have right : ∀ x y, B.rel x y → (A.tensor B).rel (.inr x) (.inr y) := by
    refine flow_le (d := B.tile) (p := B.order)
      (R := fun x y => (A.tensor B).rel (.inr x) (.inr y)) (fun _ _ _ => Relation.TransGen.trans) ?_
    intro i
    apply (List.pairwise_map (f := Sum.inr) (R := (A.tensor B).rel)).mp
    rw [← A.slice_right B i]
    exact flow_slice _ _ _
  funext a b
  apply propext
  refine ⟨flow_le t u a b,?_⟩
  cases a <;> cases b
  · exact left _ _
  · exact nofun
  · exact nofun
  · exact right _ _

end Board
end WeakUnits.Rewriting
