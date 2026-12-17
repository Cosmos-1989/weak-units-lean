module
public import WeakUnits.FactorEvents

@[expose] public section

/-! # The poset of positive factorizations, including the trivial one -/
namespace WeakUnits.Words
open Orders Factorizations
variable {G C E : Type} {M : Model G C} {a : C}

def Finer (M : Model G C) (a : C) (p q : List C) : Prop :=
  ∃ l K L, M.presents a l ∧ Blocks M l K p ∧ Blocks M l L q ∧ K.Sublist L

namespace Events
variable (D : Events M a E) [DecidableEq E] {p q : List C} {U V : List (E → Bool)}

def Matches (p : List C) (U : List (E → Bool)) :=
  ∃ s l K, D.run s l ∧ Blocks M l K p ∧ ideals s K = U

theorem matches_factors (h : D.Matches p U) : Factors M a p := by
  obtain ⟨_,_,_,r,b,_⟩ := h
  exact ⟨_,_,D.valid.mpr ⟨_,r⟩,b⟩

theorem matches_chain (h : D.Matches p U) : Chain D.rel U := by
  obtain ⟨_,_,_,r,b,rfl⟩ := h
  exact ideals_chain (D.full r) (D.distinct r) (D.orders r).2
    (by rw [D.size r]; exact b.positions)

theorem equal (h : D.Matches p U) (g : D.Matches q V) : p = q ↔ U = V := by
  obtain ⟨_,_,_,r,b,rfl⟩ := h
  obtain ⟨_,_,_,s,c,rfl⟩ := g
  exact D.classify r s b c

theorem realize (hc : Chain D.rel U) : ∃ s l K, D.run s l ∧ Positions l.length K ∧
    ideals s K = U := by
  obtain ⟨w,perm,ext,cuts⟩ := realize_chain _ _ D.start U
    (fun p hp => (hc.2 p hp).1) (hc.1.imp fun h => h.1)
  obtain ⟨l,h⟩ := D.schedule perm ext
  let count := fun p => (w.filter p).length
  refine ⟨w,l,U.map count,h,⟨List.pairwise_map.mpr ?_,?_⟩,?_⟩
  · exact hc.1.imp (fun h' => strict_index _ h' (D.full h))
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    obtain ⟨_,⟨a,ha⟩,⟨b,hb⟩⟩ := hc.2 p hp
    rw [← D.size h]
    refine ⟨List.length_pos_of_mem (List.mem_filter.mpr ⟨D.full h a,ha⟩),?_⟩
    apply Nat.lt_of_not_ge
    intro g
    have f : w.filter p = w := List.filter_sublist.eq_of_length_le g
    exact Bool.false_ne_true (hb.symm.trans (List.filter_eq_self.mp f b (D.full h b)))
  · unfold ideals
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun p hp => initial_count (D.full h) (cuts p hp))).trans
      (List.map_id _)

theorem factors_iff (p : List C) :
    Factors M a p ↔ ∃ U, D.Matches p U ∧ ∀ V, D.Matches p V → V = U := by
  constructor
  · rintro ⟨l,K,h,b⟩
    obtain ⟨s,r⟩ := D.valid.mp h
    have z : D.Matches p (ideals s K) := ⟨s,l,K,r,b,rfl⟩
    exact ⟨_,z,fun _ t => (D.equal t z).mp rfl⟩
  rintro ⟨_,h,_⟩
  exact D.matches_factors h

theorem chain_iff (pos : D.base ≠ []) (U : List (E → Bool)) :
    Chain D.rel U ↔ ∃ p, D.Matches p U ∧ ∀ q, D.Matches q U → q = p := by
  constructor
  · intro hc
    obtain ⟨s,l,K,t,v,rfl⟩ := D.realize hc
    have n : l ≠ [] := List.length_pos_iff.mp
      (((D.orders t).1.length_eq.trans (D.size t)) ▸ List.length_pos_iff.mpr pos)
    obtain ⟨p,b⟩ := Blocks.exists_list (D.valid.mpr ⟨_,t⟩) n v
    have z : D.Matches p (ideals s K) := ⟨s,l,K,t,b,rfl⟩
    exact ⟨_,z,fun _ m => (D.equal m z).mpr rfl⟩
  rintro ⟨_,h,_⟩
  exact D.matches_chain h

theorem refinement (h : D.Matches p U) (g : D.Matches q V) : Finer M a p q ↔ U.Sublist V := by
  constructor
  · rintro ⟨l,K,L,t,b,c,d⟩
    obtain ⟨s,r⟩ := D.valid.mp t
    have u : D.Matches p (ideals s K) := ⟨_,_,_,r,b,rfl⟩
    have v : D.Matches q (ideals s L) := ⟨_,_,_,r,c,rfl⟩
    rw [(D.equal h u).mp rfl,(D.equal g v).mp rfl]
    exact d.map _
  intro sub
  obtain ⟨s,l,K,r,b,rfl⟩ := h
  obtain ⟨t,k,L,u,c,rfl⟩ := g
  have d := sub.map (fun v => (D.base.filter v).length)
  rw [D.recover r b,D.recover u c] at d
  have pos := b.positions
  rw [← D.size r,(D.perm r u).length_eq,D.size u] at pos
  have w := D.valid.mpr ⟨_,u⟩
  obtain ⟨p',f⟩ := Blocks.exists_list w c.nonempty.1 pos
  have e : p = p' := by
    apply (D.classify r u b f).mpr
    conv => rhs; rw [← D.recover r b]
    unfold ideals
    rw [List.map_map]
    symm
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (sub.subset hv)
    simp only [Function.comp_apply,id_eq,((D.orders u).1.filter _).length_eq]
    exact initial_count (D.full u) (initial_cut (D.distinct u) j)
  subst p'
  exact ⟨_,_,_,w,f,c,d⟩

theorem trivial_iff (h : D.Matches p U) : p = [a] ↔ U = [] := by
  obtain ⟨s,l,K,t,b,rfl⟩ := h
  exact D.classify t t b (.one b.nonempty.1 (D.valid.mpr ⟨_,t⟩))

end Events
end WeakUnits.Words
