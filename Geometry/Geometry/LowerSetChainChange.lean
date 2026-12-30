module
public import Geometry.IntrinsicSlotEvents

@[expose] public section

/-! # Changing the order labelling a family of cuts -/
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
section
variable {α β γ : Type} [PartialOrder α] [PartialOrder β] [PartialOrder γ]

abbrev OnOrder (α : Type) [PartialOrder α] :=
  {s : Set (LowerSet α) // s ⊆ Set.Ioo ⊥ ⊤ ∧ ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u}

theorem internal (e : LowerSet α ≃o LowerSet β) (x : LowerSet α) :
    e x ∈ Set.Ioo ⊥ ⊤ ↔ x ∈ Set.Ioo ⊥ ⊤ := by
  rw [Set.mem_Ioo,Set.mem_Ioo,← e.map_bot,← e.map_top,e.lt_iff_lt,e.lt_iff_lt]

def forward (e : LowerSet α ≃o LowerSet β) (s : OnOrder α) : OnOrder β := by
  refine ⟨e '' s.val,?_,?_⟩
  · rintro _ ⟨x,h,rfl⟩
    exact (internal e x).mpr (s.property.1 h)
  · rintro _ ⟨x,h,rfl⟩ _ ⟨y,k,rfl⟩
    exact (s.property.2 x h y k).imp (fun g => e.monotone g) (fun g => e.monotone g)

def relabel (e : α ≃o β) : OnOrder β ≃o OnOrder α where
  toFun := forward (LowerSet.map e).symm
  invFun := forward (LowerSet.map e)
  left_inv s := by
    apply Subtype.ext
    simp only [forward,Set.image_image,OrderIso.apply_symm_apply,Set.image_id']
  right_inv s := by
    apply Subtype.ext
    simp only [forward,Set.image_image,OrderIso.symm_apply_apply,Set.image_id']
  map_rel_iff' := Set.image_subset_image_iff (LowerSet.map e).symm.injective

def pre (j : α ↪o β) (v : LowerSet β) : LowerSet α where
  carrier := j ⁻¹' (v : Set β)
  lower' := fun _ _ t => v.lower (j.monotone t)

theorem mem_relabel (e : α ≃o β) (s : OnOrder β) (u : LowerSet α) :
    u ∈ (relabel e s).val ↔ LowerSet.map e u ∈ s.val :=
  ⟨fun ⟨_,h,t⟩ => ((LowerSet.map e).symm_apply_eq.mp t) ▸ h,
    fun h => ⟨_,h,(LowerSet.map e).symm_apply_apply u⟩⟩
end

end
end WeakUnits.Geometry.Subdivision.SlotCuts
