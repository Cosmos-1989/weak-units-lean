module
public import Geometry.SlotCutEquivalence

@[expose] public section

/-! # Restriction is inverse image followed by deletion of the two extreme cuts -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open WeakUnits.CutMaps (Thin)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels Across Slots)
open Words Cutting Orders
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
    {P Q H : K.E a → Prop}
variable (h : ∀ i, Q i → P i) (k : ∀ i, H i → Q i)

def inclusion : Local K a Q ↪o Local K a P where
  toFun i := ⟨i.val,h _ i.property⟩
  inj' := fun _ _ e => Subtype.ext (congrArg (fun t : Local K a P => t.val) e)
  map_rel_iff' := Iff.rfl

def pull (u : Cuts K a P) : Cuts K a Q where
  carrier := (inclusion h) ⁻¹' (u : Set (Local K a P))
  lower' := fun _ _ e => u.lower ((inclusion h).monotone e)

theorem bits_pull (u : Cuts K a P) : Levels.mask Q (bits u) = bits (pull h u) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [Levels.mark,bit,bit]
  exact ⟨fun ⟨v,_,m⟩ => ⟨v,m⟩,fun ⟨v,m⟩ => ⟨v,h _ v,m⟩⟩

def restrict (s : Chains K a P) : Chains K a Q :=
  extract (Levels.crop h (pack s))

theorem cuts (s : Chains K a P) :
    (restrict h s).val = Set.Ioo ⊥ ⊤ ∩ pull h '' s.val := by
  ext v
  change Across Q (bits v) ∧ (∃ p, (pack s).has p ∧ Levels.mask Q p = bits v) ↔ _
  rw [interior]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_,⟨u,z,rfl⟩,e⟩
    exact ⟨u,z,inj ((bits_pull h u).symm.trans e)⟩
  · rintro ⟨u,z,rfl⟩
    exact ⟨_,⟨u,z,rfl⟩,bits_pull h u⟩

theorem refl (s : Chains K a P) : restrict (fun _ => id) s = s := by
  unfold restrict
  rw [Levels.unit,extract_pack]

theorem comp (s : Chains K a P) :
    restrict k (restrict h s) = restrict (fun i t => h i (k i t)) s := by
  unfold restrict
  rw [pack_extract,Levels.mul]

end
end WeakUnits.Geometry.Subdivision.SlotCuts
