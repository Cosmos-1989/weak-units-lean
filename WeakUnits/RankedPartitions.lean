module
public import WeakUnits.SlotOrdinals
public import WeakUnits.ThinIso

@[expose] public section

/-! # Ordered nonempty blocks of a slot, including the empty slot -/

namespace WeakUnits.Cutting
open Join Orders CutMaps
noncomputable section
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop} {n m l : Nat}

/-- A presentation by blocks assigns each event to its unique block.
Surjectivity excludes empty blocks. The comparison is weak, so two
comparable events may still occur in the same factor. -/
structure Ranked (R : E → E → Prop) (P : E → Prop) where
  size : Nat
  block : Subtype P → Fin size
  onto : Function.Surjective block
  ordered : ∀ x y, R x.val y.val → (block x).val ≤ (block y).val

namespace Ranked
variable (A : Ranked R P)

theorem empty : A.size = 0 ↔ ∀ x, ¬ P x := by
  constructor
  · intro h x e
    have := (A.block ⟨x,e⟩).isLt
    omega
  intro h
  apply Classical.byContradiction
  intro w
  obtain ⟨x,_⟩ := A.onto ⟨0,Nat.pos_of_ne_zero w⟩
  exact h x.val x.property

def initial (i : Nat) (x : E) : Bool := by
  classical
  exact decide (∃ h : P x, (A.block ⟨x,h⟩).val < i)

theorem mem {i : Nat} {x : E} :
    A.initial i x = true ↔ ∃ h : P x, (A.block ⟨x,h⟩).val < i := by simp [initial]

theorem at_event (x : Subtype P) (i : Nat) :
    A.initial i x.val = true ↔ (A.block x).val < i :=
  A.mem.trans ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.property,h⟩⟩

theorem zero_prefix : A.initial 0 = zero :=
  funext fun _ => Bool.eq_false_iff.mpr fun h => Nat.not_lt_zero _ (A.mem.mp h).choose_spec

theorem last_prefix : A.initial A.size = total P := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [A.mem,total_iff]
  exact ⟨fun h => h.choose,fun e => ⟨e,(A.block _).isLt⟩⟩

theorem monotone {i j} (e : i ≤ j) : Included (A.initial i) (A.initial j) :=
  fun _ h => let ⟨u,k⟩ := A.mem.mp h
             A.mem.mpr ⟨u,Nat.lt_of_lt_of_le k e⟩

theorem reflects {i j} (hi : i ≤ A.size) (e : Included (A.initial i) (A.initial j)) :
    i ≤ j := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨x,hx⟩ := A.onto ⟨j,Nat.lt_of_lt_of_le h hi⟩
  have a : (A.block x).val = j := congrArg Fin.val hx
  have v := (A.at_event x j).mp (e x.val ((A.at_event x i).mpr (by omega)))
  omega

theorem across {i} (hi : i < A.size) (l : 0 < i) : Across P (A.initial i) := by
  obtain ⟨x,hx⟩ := A.onto ⟨0,Nat.lt_trans l hi⟩
  obtain ⟨y,hy⟩ := A.onto ⟨i,hi⟩
  have e : (A.block x).val = 0 := congrArg Fin.val hx
  have u : (A.block y).val = i := congrArg Fin.val hy
  exact ⟨⟨x.val,x.property,(A.at_event x i).mpr (by omega)⟩,
    ⟨y.val,y.property,Bool.eq_false_iff.mpr (fun h => by have := (A.at_event y i).mp h; omega)⟩⟩

def cuts : Levels R P where
  has p := ∃ i, ∃ _h : i < A.size, 0 < i ∧ A.initial i = p
  across := by rintro _ ⟨_,h,l,rfl⟩; exact A.across h l
  support := by rintro _ ⟨_,_,_,rfl⟩ _ h; exact (A.mem.mp h).choose
  ideal := by
    rintro _ ⟨i,_,_,rfl⟩ x y hx r h
    obtain ⟨hy,e⟩ := A.mem.mp h
    exact A.mem.mpr ⟨hx,Nat.lt_of_le_of_lt (A.ordered ⟨x,hx⟩ ⟨y,hy⟩ r) e⟩
  chain := by
    rintro _ _ ⟨i,_,_,rfl⟩ ⟨j,_,_,rfl⟩
    exact (Nat.le_total i j).imp (A.monotone) (A.monotone)

def scale : Scale A.cuts A.size where
  cut i _ := A.initial i
  first := A.zero_prefix
  last := A.last_prefix
  order _ _ h _ := ⟨A.reflects h,A.monotone⟩
  inner _ := Iff.rfl

end Ranked

end
end WeakUnits.Cutting
