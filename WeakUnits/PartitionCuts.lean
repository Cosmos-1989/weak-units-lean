module
public import WeakUnits.PartitionOrder

@[expose] public section

/-! # The partition order and the ideal-chain order agree -/

namespace WeakUnits.Cutting
open Join Orders CutMaps
noncomputable section
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop} {n m l : Nat}

namespace Ranked
variable {A B D : Ranked R P}

theorem first_missing (A : Ranked R P) {p : E → Bool} (u : Subtype P) (e : p u.val = false) :
    ∃ x : Subtype P, p x.val = false ∧
      ∀ y : Subtype P, (A.block y).val < (A.block x).val → p y.val = true := by
  suffices h : ∀ k, ∀ z : Subtype P, p z.val = false → (A.block z).val ≤ k →
      ∃ x : Subtype P, p x.val = false ∧
        ∀ y : Subtype P, (A.block y).val < (A.block x).val → p y.val = true from
    h _ u e (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun z w v => ⟨z,w,fun y a => False.elim (by omega)⟩
  | succ k ih =>
    intro z w v
    by_cases h : ∃ y : Subtype P, (A.block y).val < (A.block z).val ∧ p y.val = false
    · obtain ⟨y,t,s⟩ := h
      exact ih y s (by omega)
    refine ⟨z,w,fun y a => ?_⟩
    cases e : p y.val with
    | false => exact False.elim (h ⟨y,a,e⟩)
    | true => rfl

theorem separates (A : Ranked R P) (x y : Subtype P) :
    (A.block x).val < (A.block y).val ↔
      ∃ p, A.cuts.has p ∧ p x.val = true ∧ p y.val = false := by
  constructor
  · intro k
    exact ⟨A.initial (A.block y).val,⟨_,(A.block y).isLt,Nat.zero_lt_of_lt k,rfl⟩,
      (A.at_event x _).mpr k,Bool.eq_false_iff.mpr fun h =>
        Nat.lt_irrefl _ ((A.at_event y _).mp h)⟩
  rintro ⟨_,⟨i,_,_,rfl⟩,v,w⟩
  exact Nat.lt_of_lt_of_le ((A.at_event x i).mp v) (Nat.le_of_not_lt fun e =>
    Bool.false_ne_true (w.symm.trans ((A.at_event y i).mpr e)))

theorem cuts_iff : Refines A B ↔ ∀ p, A.cuts.has p → B.cuts.has p := by
  constructor
  · intro h p hp
    obtain ⟨y,hy,w⟩ := (A.cuts.across hp).2
    obtain ⟨x,e,m⟩ := B.first_missing (p := p) ⟨y,hy⟩ w
    have a (z : Subtype P) (k : p z.val = true) : (B.block z).val < (B.block x).val :=
      h z x ((A.separates z x).mpr ⟨p,hp,k,e⟩)
    obtain ⟨z,hz,u⟩ := (A.cuts.across hp).1
    refine ⟨_,(B.block x).isLt,Nat.zero_lt_of_lt (a ⟨z,hz⟩ u),?_⟩
    funext t
    apply Bool.eq_iff_iff.mpr
    rw [B.mem]
    exact ⟨fun ⟨ht,l⟩ => m ⟨t,ht⟩ l,fun l =>
      ⟨A.cuts.support hp t l,a ⟨t,A.cuts.support hp t l⟩ l⟩⟩
  intro h x y e
  obtain ⟨p,hp,k,v⟩ := (A.separates x y).mp e
  exact (B.separates x y).mpr ⟨p,h p hp,k,v⟩

theorem cuts_injective : Function.Injective (cuts (R := R) (P := P)) := by
  intro A B h
  exact Refines.antisymm (cuts_iff.mpr (fun p e => h ▸ e))
    (cuts_iff.mpr (fun p e => h.symm ▸ e))

def ofCuts (h : Listed E) (F : Levels R P) : Ranked R P :=
  (Scale.partition_exists h F).choose

theorem cuts_of (h : Listed E) (F : Levels R P) : (ofCuts h F).cuts = F :=
  (Scale.partition_exists h F).choose_spec

theorem of_cuts (h : Listed E) (A : Ranked R P) : ofCuts h A.cuts = A :=
  cuts_injective (cuts_of _ _)

end Ranked
end
end WeakUnits.Cutting
