module
public import Geometry.OrderedCutSupport

@[expose] public section

/-! # Recovering a list of strict cuts from the support of a nonempty flag -/
namespace WeakUnits.Geometry.Subdivision.CutOrder
open CategoryTheory
open WeakUnits.CutMaps (Thin Face flags face_eq)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels)
open Words Cutting Orders Factorizations
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
theorem support_onto (f : Face (WeakUnits.Subdivision.ideals (K.R a))) :
    ∃ u : Nontrivial K a, support u = f := by
  obtain ⟨l,v⟩ := enumerate (K.listed a) (Levels.whole f)
  obtain ⟨u,e⟩ := decode (K := K) (a := a) v.chain
  have ne : u.val ≠ [] := by
    obtain ⟨p,t⟩ := f.nonempty
    have k : p.val ∈ encode u := e.symm ▸ (v.mem p.val).mpr ⟨p.property,t⟩
    intro b
    unfold Occurrence.encode at k
    rw [b,List.map_nil] at k
    exact List.not_mem_nil k
  refine ⟨⟨⟨u⟩,ne⟩,face_eq (fun p => ?_)⟩
  change p.val ∈ encode u ↔ f.has p
  rw [e,v.mem]
  exact ⟨fun ⟨_,q⟩ => q, fun q => ⟨p.property,q⟩⟩

def flagOrder (K : Book M) (a : C) : Nontrivial K a ≃o Supports K a where
  toEquiv := Equiv.ofBijective (fun u => support u) (by
    constructor
    · intro u v e
      have h : support u = support v := e
      exact le_antisymm ((support_le u v).mp (h ▸ (flags _).refl _))
        ((support_le v u).mp (h ▸ (flags _).refl _))
    exact support_onto)
  map_rel_iff' := support_le _ _

theorem key_iff (u : Nontrivial K a) (p : (WeakUnits.Subdivision.ideals (K.R a)).Obj) :
    (support u).has p ↔ lower (K := K) (a := a) p.property.1 ∈ u.val.flag.val := by
  change p.val ∈ encode u.val.flag ↔ _
  unfold Occurrence.encode
  have e := select_lower (K := K) (a := a) p.property.1
  constructor
  · intro h
    obtain ⟨q,v,k⟩ := List.mem_map.mp h
    exact select_injective (k.trans e.symm) ▸ v
  exact fun h => List.mem_map.mpr ⟨_,h,e⟩

end
end WeakUnits.Geometry.Subdivision.CutOrder
