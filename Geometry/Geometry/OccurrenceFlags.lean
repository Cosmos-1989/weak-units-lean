module
public import Geometry.OccurrenceIdeals

@[expose] public section

/-! # Strict flags in the open interval of nontrivial lower sets -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}
open Orders Factorizations

theorem select_proper (u : Closed K a) :
    ProperIdeal (K.R a) (select u) ↔ u ∈ Set.Ioo ⊥ ⊤ := by
  constructor
  · rintro ⟨_,⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨bot_lt_iff_ne_bot.mpr (fun g => ?_),lt_top_iff_ne_top.mpr (fun g => ?_)⟩
    · exact LowerSet.notMem_bot (g ▸ (select_iff u x).mp hx)
    · have t : Events.mk y ∈ u := g.symm ▸ LowerSet.mem_top
      exact Bool.false_ne_true (hy.symm.trans ((select_iff u y).mpr t))
  · rintro ⟨b,t⟩
    refine ⟨select_ideal _,?_,?_⟩
    · obtain ⟨x,h⟩ := Set.ne_empty_iff_nonempty.mp
        (mt LowerSet.coe_eq_empty.mp b.ne')
      exact ⟨x.name,(select_iff u _).mpr h⟩
    · by_contra g
      apply t.ne
      apply top_unique
      apply LowerSet.coe_subset_coe.mp
      intro x _
      exact (select_iff u x.name).mp (Bool.eq_true_of_not_eq_false (fun e => g ⟨_,e⟩))

abbrev Flag (K : Book M) (a : C) :=
  {l : List (Closed K a) // l.Pairwise (· < ·) ∧ ∀ u ∈ l, u ∈ Set.Ioo ⊥ ⊤}

theorem chain_map (l : List (Closed K a)) :
    Chain (K.R a) (l.map select) ↔
      l.Pairwise (· < ·) ∧ ∀ u ∈ l, u ∈ Set.Ioo ⊥ ⊤ := by
  simp only [Chain,List.pairwise_map,select_lt,List.forall_mem_map,select_proper]

def encode (l : Flag K a) := l.val.map select

theorem encode_injective : Function.Injective (encode (K := K) (a := a)) :=
  fun _ _ h => Subtype.ext ((List.map_injective_iff.mpr select_injective) h)

theorem encode_chain (l : Flag K a) : Chain (K.R a) (encode l) :=
  (chain_map _).mpr l.property

theorem decode {v : List (K.E a → Bool)} (h : Chain (K.R a) v) :
    ∃ l : Flag K a, encode l = v := by
  let s := v.attach.map fun f => lower (h.2 f.val f.property).1
  have r : s.map select = v := by
    simp only [s,List.map_map,Function.comp_def,select_lower,List.attach_map_subtype_val]
  exact ⟨⟨s,(chain_map s).mp (r.symm ▸ h)⟩,r⟩

theorem sublist_iff (l k : Flag K a) :
    (encode l).Sublist (encode k) ↔ l.val.Sublist k.val := by
  refine ⟨fun g => ?_,fun g => g.map _⟩
  obtain ⟨s,h,e⟩ := List.sublist_map_iff.mp g
  exact (List.map_injective_iff.mpr select_injective e).symm ▸ h

end
end WeakUnits.Geometry.Occurrence
