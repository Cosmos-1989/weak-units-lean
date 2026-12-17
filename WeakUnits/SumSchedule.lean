module
public import WeakUnits.BoardOrder
public import WeakUnits.EventTransport

@[expose] public section

/-! # Synchronous cuts of disjoint event orders -/
namespace WeakUnits.Rewriting
open Words Factorizations
variable {I J : Type} {R : I → I → Prop} {S : J → J → Prop}
  {p q : List I} {r s : List J}

theorem sum_extensions (a : Orders.Extends R (p ++ q)) (b : Orders.Extends S (r ++ s)) :
    Orders.Extends (sumOrder R S) (sumList p r ++ sumList q s) := by
  simp only [Orders.Extends,List.pairwise_append] at a b
  simp only [Orders.Extends,sumList,List.pairwise_append,List.pairwise_map,
    List.mem_append,List.mem_map,sumOrder]
  refine ⟨⟨a.1,b.1,?_⟩,⟨a.2.1,b.2.1,?_⟩,?_⟩
  · rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩; exact id
  · rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩; exact id
  rintro _ (⟨i,e,rfl⟩|⟨i,e,rfl⟩) _ (⟨j,f,rfl⟩|⟨j,f,rfl⟩)
  · exact a.2.2 i e j f
  · exact id
  · exact id
  exact b.2.2 i e j f

theorem sum_perm {u : List I} {v : List J} (a : u.Perm (p ++ q)) (b : v.Perm (r ++ s)) :
    (sumList u v).Perm (sumList p r ++ sumList q s) := by
  refine ((a.map Sum.inl).append (b.map Sum.inr)).trans ?_
  have t : (q.map Sum.inl ++ r.map Sum.inr).Perm
      (r.map (Sum.inr : J → I ⊕ J) ++ q.map Sum.inl) := List.perm_append_comm
  simpa only [sumList,List.map_append,List.append_assoc] using
    ((t.append_right (s.map Sum.inr)).append_left (p.map Sum.inl))

theorem sum_initial [DecidableEq I] [DecidableEq J] (p q : List I) (r s : List J) :
    initial (sumList p r ++ sumList q s) (sumList p r).length =
      Sum.elim (initial (p ++ q) p.length) (initial (r ++ s) r.length) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [initial_append]
  cases i <;> simp [initial_append,sumList]

namespace Board
variable {P : Rules} (A B : Board P)

theorem sum_route {p q : List A.Event} {r s : List B.Event}
    (h : Orders.Route (overlap A.tile) A.order (p ++ q))
    (g : Orders.Route (overlap B.tile) B.order (r ++ s)) :
    Orders.Route (overlap (A.tiles B)) (sumList A.order B.order)
      (sumList p r ++ sumList q s) := by
  apply (schedule_iff _ (A.tensor B).nodup (A.tensor B).finite).mpr
  refine ⟨sum_perm h.perm g.perm,?_⟩
  change Orders.Extends (A.tensor B).rel _
  rw [A.tensor_order]
  exact sum_extensions ((schedule_iff _ A.nodup A.finite).mp h).2
    ((schedule_iff _ B.nodup B.finite).mp g).2

end Board
end WeakUnits.Rewriting
