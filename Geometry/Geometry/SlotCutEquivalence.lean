module
public import Geometry.SlotCutChains
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! # Recovering exactly the finite chains of lower sets, including the empty chain -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open WeakUnits.CutMaps (Thin)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels Across Slots)
open Words Cutting Orders
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
    {P Q H : K.E a → Prop}
def pack (s : Chains K a P) : Levels (K.R a) P where
  has f := ∃ u ∈ s.val, bits u = f
  across := by
    rintro _ ⟨u,h,rfl⟩
    exact (interior _).mpr (s.property.1 h)
  support := by
    rintro _ ⟨u,_,rfl⟩ i h
    exact ((bit u i).mp h).choose
  ideal := by
    rintro _ ⟨u,_,rfl⟩ i j t h g
    obtain ⟨k,b⟩ := (bit u j).mp g
    exact (bit u i).mpr ⟨t,u.lower (show (⟨⟨i⟩,t⟩ : Local K a P) ≤ ⟨⟨j⟩,k⟩ from
      show (Events.mk i : Events K a) ≤ ⟨j⟩ from .inr h) b⟩
  chain := by
    rintro _ _ ⟨u,h,rfl⟩ ⟨v,g,rfl⟩
    exact (s.property.2 u h v g).imp (included u v).mpr (included v u).mpr

theorem extract_pack (s : Chains K a P) : extract (pack s) = s := by
  apply Subtype.ext
  ext u
  exact ⟨fun ⟨_,h,e⟩ => inj e ▸ h,fun h => ⟨u,h,rfl⟩⟩

theorem pack_extract (A : Levels (K.R a) P) : pack (extract A) = A :=
  extract_injective (extract_pack _)

theorem finite (K : Book M) (a : C) (P : K.E a → Prop) : Finite (Chains K a P) := by
  have : Finite (K.E a) := Finite.of_surjective _ (names K a).surjective
  have : Finite (Cuts K a P) := Finite.of_injective _ (inj (K := K) (a := a) (P := P))
  unfold Chains
  infer_instance

theorem vacuous (h : IsEmpty (Local K a P)) (s : Chains K a P) : s.val = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro u v
  obtain ⟨⟨i,t,_⟩,_⟩ := (interior u).mpr (s.property.1 v)
  exact h.false ⟨⟨i⟩,t⟩

end
end WeakUnits.Geometry.Subdivision.SlotCuts
