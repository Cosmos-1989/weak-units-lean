module
public import WeakUnits.PartitionTheorems

@[expose] public section

/-! # The coarsest partition, including slots with no events -/

namespace WeakUnits.Cutting
open Join CutMaps
noncomputable section
variable {E : Type} {R : E → E → Prop} {P Q : E → Prop} {I B J : Thin}

namespace Ranked

def coarsest (R : E → E → Prop) (P : E → Prop) : Ranked R P := by
  classical
  by_cases h : Nonempty (Subtype P)
  · exact ⟨1,fun _ => 0,fun i => ⟨Classical.choice h,Subsingleton.elim _ _⟩,fun _ _ _ => Nat.le_refl _⟩
  exact ⟨0,fun x => False.elim (h ⟨x⟩),fun i => Fin.elim0 i,
    fun x => False.elim (h ⟨x⟩)⟩

theorem coarsest_size (R : E → E → Prop) (P : E → Prop) : (coarsest R P).size ≤ 1 := by
  unfold coarsest
  split
  · exact Nat.le_refl _
  exact Nat.zero_le _

theorem bottom (A : Ranked R P) (h : A.size ≤ 1) (B : Ranked R P) : A.Refines B := by
  intro x y u
  have v := (A.block y).isLt
  omega

theorem coarsest_iff (A : Ranked R P) : A.size ≤ 1 ↔ coarsest R P = A :=
  ⟨fun h => Refines.antisymm (bottom _ (coarsest_size _ _) _) (bottom _ h _),
    fun e => e ▸ coarsest_size _ _⟩

theorem restrict_size (A : Ranked R P) (h : Listed E) (j : ∀ x, Q x → P x)
    (k : A.size ≤ 1) : (A.restrict h j).size ≤ 1 := by
  apply Nat.le_of_not_lt
  intro l
  let i : Fin (A.restrict h j).size := ⟨0,by omega⟩
  let u : Fin (A.restrict h j).size := ⟨1,l⟩
  have z := (A.order_surviving h j i u).mpr (show 0 < 1 from Nat.zero_lt_succ _)
  have v := (A.surviving h j u).isLt
  omega

theorem coarsest_restrict (R : E → E → Prop) (h : Listed E) (j : ∀ x, Q x → P x) :
    (coarsest R P).restrict h j = coarsest R Q :=
  ((coarsest_iff _).mp (restrict_size _ h j (coarsest_size _ _))).symm

end Ranked

end
end WeakUnits.Cutting
