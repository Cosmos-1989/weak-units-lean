module
public import WeakUnits.Macro

@[expose] public section

/-! # Translating a topological order to a schedule with consecutive blocks -/
namespace WeakUnits.Rewriting
open Orders
variable {P : Rules} {E B : Type} {d : E → Tile P} {p : List E}

/-- The partition contains a singleton for every untouched box. -/
structure Partition (d : E → Tile P) (p : List E) (B : Type) where
  nodup : p.Nodup
  finite : ∀ e, e ∈ p
  part : B → Block d
  owner : E → B
  owns : ∀ e b, owner e = b ↔ e ∈ (part b).code
  occurs : ∀ b, (part b).occurs p

theorem remove_repeats (l : List B) : ∃ q : List B, q.Nodup ∧ ∀ a, a ∈ q ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[],.nil,fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨q,n,t⟩ := ih
    by_cases h : a ∈ q
    · refine ⟨q,n,fun b => ⟨fun z => List.mem_cons_of_mem _ ((t b).mp z),?_⟩⟩
      intro z
      rcases List.mem_cons.mp z with rfl|k
      · exact h
      exact (t _).mpr k
    exact ⟨a::q,List.nodup_cons.mpr ⟨h,n⟩,by simp only [List.mem_cons,t,implies_true]⟩

theorem arrange (r : B → Nat) (inj : Function.Injective r)
    (l : List B) (all : ∀ a, a ∈ l) :
    ∃ q : List B, (∀ b, b ∈ q) ∧ q.Pairwise (fun a b => r a < r b) := by
  obtain ⟨p,h,e⟩ := remove_repeats l
  let le := fun a b => decide (r a ≤ r b)
  have perm := List.mergeSort_perm p le
  refine ⟨p.mergeSort le, fun a => perm.mem_iff.mpr ((e a).mpr (all a)),?_⟩
  have nd := perm.symm.nodup h
  have sorted := List.pairwise_mergeSort (le := le)
    (by simp only [le,decide_eq_true_eq]; intro a b c; exact Nat.le_trans)
    (by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; intro a b; exact Nat.le_total _ _) p
  rw [List.pairwise_iff_getElem] at sorted ⊢
  unfold List.Nodup at nd
  rw [List.pairwise_iff_getElem] at nd
  intro i j hi hj ij
  have u := sorted i j hi hj ij
  exact Nat.lt_of_le_of_ne (of_decide_eq_true u) fun k => nd _ _ hi hj ij (inj k)

namespace Partition
variable (D : Partition d p B)

def diagram : Planar.Diagram E B :=
  Planar.Diagram.ofSlices (slice d p) D.owner (fun b => (D.part b).left)
    (fun b => (D.part b).right) (fun b => (D.part b).pos) (by
      intro b i
      rw [(show ((D.part b).left ≤ i ∧ i < (D.part b).right) ↔ Hit d (D.part b).code i
        from (D.part b).support i)]
      exact ⟨fun ⟨x,h,t⟩ => ⟨x,(D.owns x b).mpr h,slice_mem.mpr ⟨D.finite x,t⟩⟩,
        fun ⟨x,h,t⟩ => ⟨x,(D.owns x b).mp h,(slice_mem.mp t).2⟩⟩)

theorem cover (b : B) : b ∈ p.map D.owner := by
  obtain ⟨x,t⟩ := List.exists_mem_of_ne_nil _ (D.part b).used
  exact List.mem_map.mpr ⟨x,D.finite x,(D.owns x b).mpr t⟩

theorem disjoint (a b : B) (e : E) (h : e ∈ (D.part a).code) (t : e ∈ (D.part b).code) :
    a = b := ((D.owns e a).mpr h).symm.trans ((D.owns e b).mpr t)

theorem inside (b : B) :
    (D.part b).code.Nodup ∧ Orders.Extends (flow d p) (D.part b).code := by
  obtain ⟨l,r,t⟩ := D.occurs b
  have nd := t.perm.nodup D.nodup
  have f := ((schedule_iff d D.nodup D.finite).mp t).2
  exact ⟨(List.pairwise_append.mp (List.pairwise_append.mp nd).1).2.1,
    (List.pairwise_append.mp (List.pairwise_append.mp f).1).2.1⟩

theorem group_perm {q : List B} (n : q.Nodup) (all : ∀ a, a ∈ q) :
    p.Perm (Macro.names D.part q) := by
  have nd : (Macro.names D.part q).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun b _ => (D.inside b).1,n.imp ?_⟩
    intro a b h x u y v e
    subst y
    exact h (D.disjoint _ _ x u v)
  apply (List.perm_ext_iff_of_nodup D.nodup nd).mpr
  intro x
  exact ⟨fun _ => List.mem_flatMap.mpr ⟨D.owner x,all _,(D.owns x _).mp rfl⟩,
    fun _ => D.finite x⟩

theorem schedule (r : B → Nat) (inj : Function.Injective r)
    (inc : ∀ a b, flow d p a b → D.owner a ≠ D.owner b → r (D.owner a) < r (D.owner b)) :
    ∃ q : List B, q.Nodup ∧ (∀ a, a ∈ q) ∧ Route (overlap d) p (Macro.names D.part q) := by
  obtain ⟨q,all,pw⟩ := arrange r inj _ D.cover
  have nd : q.Nodup := pw.imp (fun h eq => Nat.ne_of_lt h (congrArg r eq))
  refine ⟨q,nd,all,(schedule_iff d D.nodup D.finite).mpr ⟨D.group_perm nd all,?_⟩⟩
  apply List.pairwise_flatMap.mpr
  refine ⟨fun b _ => (D.inside b).2,pw.imp ?_⟩
  intro a b less x hx y hy e
  have ax := (D.owns x a).mpr hx
  have by' := (D.owns y b).mpr hy
  have neq : D.owner y ≠ D.owner x := fun h =>
    Nat.ne_of_lt less (congrArg r (ax.symm.trans (h.symm.trans by')))
  have k := inc _ _ e neq
  rw [ax,by'] at k
  exact Nat.lt_asymm less k

end Partition
end WeakUnits.Rewriting
