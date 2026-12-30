module
public import Geometry.StrictFactorOrder
public import Geometry.StrictChartPartitions

@[expose] public section

/-! # Nonempty chains of Mathlib lower sets and their finite supports -/
namespace WeakUnits.Geometry.Subdivision.CutOrder
open CategoryTheory
open WeakUnits.CutMaps (Thin Face flags face_eq)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels)
open Words Cutting Orders Factorizations
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
abbrev Nontrivial (K : Book M) (a : C) :=
  {u : ChainOf K a // u.flag.val ≠ []}

abbrev Supports (K : Book M) (a : C) :=
  Obj (flags (WeakUnits.Subdivision.ideals (K.R a)))

def support (u : Nontrivial K a) : Face (WeakUnits.Subdivision.ideals (K.R a)) where
  has p := p.val ∈ encode u.val.flag
  nonempty := by
    obtain ⟨s,t⟩ := List.exists_mem_of_ne_nil _ u.property
    have e : select s ∈ encode u.val.flag := List.mem_map.mpr ⟨s,t,rfl⟩
    exact ⟨⟨_,(encode_chain u.val.flag).2 _ e⟩,e⟩
  finite := by
    let l := encode u.val.flag
    let f (p : {x // x ∈ l}) : (WeakUnits.Subdivision.ideals (K.R a)).Obj :=
      ⟨p.val,(encode_chain u.val.flag).2 _ p.property⟩
    refine ⟨l.attach.map f,fun p => ?_⟩
    constructor
    · intro e
      exact List.mem_map.mpr ⟨⟨p.val,e⟩,List.mem_attach _ _,rfl⟩
    intro e
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp e
    exact v.property
  chain := fun h k => (ofChain (encode_chain u.val.flag)).chain h k

theorem support_le (u v : Nontrivial K a) :
    (flags (WeakUnits.Subdivision.ideals (K.R a))).le (support u) (support v) ↔ u ≤ v := by
  change _ ↔ u.val.flag.val.Sublist v.val.flag.val
  rw [← sublist_iff]
  exact ⟨fun h => ordered_subset (encode_chain _).1 (encode_chain _).1
    (fun p e => h ⟨p,(encode_chain u.val.flag).2 p e⟩ e),fun h _ e => h.subset e⟩

end
end WeakUnits.Geometry.Subdivision.CutOrder
