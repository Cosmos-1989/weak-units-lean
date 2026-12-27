module
public import WeakUnits.ComputadPartitions

@[expose] public section

/-! # A statement in terms of ordered partitions and active ordinal maps alone -/

namespace WeakUnits.Cutting
open Join Orders CutMaps
noncomputable section
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop} {n m l : Nat}

def RecordsCuts (A : Ranked R P) (F : Levels R P) : Prop :=
  ∀ p, F.has p ↔ ∃ i, 0 < i ∧ i < A.size ∧
    ∀ x, p x = true ↔ ∃ h : P x, (A.block ⟨x,h⟩).val < i

def Collapses (A B : Ranked R P) : Prop :=
  ∃ q : Fin B.size → Fin A.size, Function.Surjective q ∧
    (∀ i j, i ≤ j → q i ≤ q j) ∧ ∀ x, q (B.block x) = A.block x

theorem records_iff (A : Ranked R P) (F : Levels R P) : RecordsCuts A F ↔ F = A.cuts := by
  constructor
  · intro k
    apply Levels.ext
    intro p
    rw [k]
    constructor
    · rintro ⟨i,l,u,w⟩
      exact ⟨i,u,l,funext fun x => Bool.eq_iff_iff.mpr (A.mem.trans (w x).symm)⟩
    rintro ⟨i,u,l,rfl⟩
    exact ⟨i,l,u,fun _ => A.mem⟩
  rintro rfl p
  constructor
  · rintro ⟨i,u,l,rfl⟩
    exact ⟨i,l,u,fun _ => A.mem⟩
  rintro ⟨i,l,u,w⟩
  exact ⟨i,u,l,funext fun x => Bool.eq_iff_iff.mpr (A.mem.trans (w x).symm)⟩

theorem ordered_partitions (h : Listed E) (R : E → E → Prop) (P : E → Prop) :
    (∀ A : Ranked R P, ∃ F, RecordsCuts A F ∧ ∀ G, RecordsCuts A G → G = F) ∧
    (∀ F : Levels R P, ∃ A, RecordsCuts A F ∧ ∀ B, RecordsCuts B F → B = A) ∧
    (∀ (A B : Ranked R P) (F G : Levels R P), RecordsCuts A F → RecordsCuts B G →
      ((∀ p, F.has p → G.has p) ↔ Collapses A B)) := by
  refine ⟨fun A => ⟨_,(records_iff _ _).mpr rfl,fun G => (records_iff _ _).mp⟩,?_,?_⟩
  · intro F
    obtain ⟨A,rfl⟩ := Scale.partition_exists h F
    exact ⟨A,(records_iff _ _).mpr rfl,fun B k =>
      Ranked.cuts_injective ((records_iff _ _).mp k).symm⟩
  intro A B F G u v
  rw [(records_iff _ _).mp u,(records_iff _ _).mp v]
  exact Ranked.cuts_iff.symm.trans Ranked.by_surjection

theorem drop_empty (h : Listed E) (A : Ranked R P) (j : ∀ x, Q x → P x) :
    ∃ B : Ranked R Q, (∃ s : Fin B.size → Fin A.size,
      (∀ u v, s u < s v ↔ u < v) ∧
      (∀ y, s (B.block y) = A.block (Ranked.includeEvent j y)) ∧
      (∀ i, (∃ k, s k = i) ↔ ∃ x : Subtype P, Q x.val ∧ A.block x = i)) ∧
    ∀ D : Ranked R Q, Collapses B D ↔
      ∃ u, Theta.Support.Ordinal.Active u ∧ A.Counts D j u ∧ ∀ v, A.Counts D j v → v = u := by
  exact ⟨A.restrict h j,⟨A.surviving h j,A.order_surviving h j,A.surviving_at h j,
    A.survives h j⟩,fun D => Ranked.by_surjection.symm.trans (A.active_iff D j h)⟩

end
end WeakUnits.Cutting
