module
public import Geometry.LowerSetChainChange

@[expose] public section

/-! # Restricting a chain along the actual embedding of a finer slot into its parent -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open WeakUnits.CutMaps (Thin)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels Across Slots)
open Words Cutting Orders
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
    {P Q H : K.E a → Prop}
variable {B : Thin} {A : Allocation B} (U : Cutting.Assembly K a A)
variable {b c : Obj B} (f : b ⟶ c) (i : A.J c)

abbrev outside (b : Obj B) (i : A.J b) := Chains K a (U.slots.occ b i)

theorem pull_commutes (u : LowerSet (ambient U b (A.parent (leOfHom f) i))) :
    (LowerSet.map (positions U c i)).symm
      (pull (K := K) (a := a) (U.slots.incl (leOfHom f) i) u) =
    pre (finer U f i) ((LowerSet.map (positions U b _)).symm u) := by
  apply LowerSet.ext
  apply Set.ext
  intro x
  change inclusion (K := K) (a := a) (U.slots.incl (leOfHom f) i)
    (positions U c i x) ∈ u ↔ positions U b _ (finer U f i x) ∈ u
  rw [commutes]
  rfl

theorem intrinsic_cuts (s : outside U b (A.parent (leOfHom f) i)) :
    (relabel (positions U c i) (restrict (K := K) (a := a) (U.slots.incl (leOfHom f) i) s)).val =
      Set.Ioo ⊥ ⊤ ∩ pre (finer U f i) '' (relabel (positions U b _) s).val := by
  ext u
  rw [mem_relabel]
  erw [cuts (K := K) (a := a) (U.slots.incl (leOfHom f) i) s]
  rw [Set.mem_inter_iff,internal,Set.mem_inter_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨v,t,e⟩
    exact ⟨_,⟨v,t,rfl⟩, (pull_commutes U f i v).symm.trans
      ((LowerSet.map (positions U c i)).symm_apply_eq.mpr e)⟩
  rintro ⟨_,⟨v,t,rfl⟩,e⟩
  exact ⟨v,t,(LowerSet.map (positions U c i)).symm_apply_eq.mp
    ((pull_commutes U f i v).trans e)⟩

end
end WeakUnits.Geometry.Subdivision.SlotCuts
