module
public import WeakUnits.SpineAttachment

@[expose] public section

/-! # The two consecutive faces at a cut give an exact subobject -/

namespace WeakUnits.Rezk.Kan.MG.Inner
open Tamsamani Transfer
noncomputable section
open Classical
open CSS (row rowMap spine)
open PastingMonos (UnionSquare)
variable {m n k l r : Nat} {p q : Shape 1} {X : Space.{1} 1}
    {A B : Part (row n)} {S : Part (row m)} {c : Delta m n}

def early (i : Fin (n+1)) : Delta i.val n :=
  ⟨fun j => ⟨j.val,by omega⟩,fun _ _ e => e⟩

def late (i : Fin (n+1)) : Delta (n-i.val) n where
  app j := ⟨i.val+j.val,by omega⟩
  mono _ _ e := Nat.add_le_add_left e _

def first (i : Fin (n+1)) : Part (row n) where
  has d := FixedSpine.Short d ∨ ∀ j, d.app j ≤ i
  stable a _ _ h := h.imp (fun r => r.pre a.1) fun r j => r (a.1.app j)

def cut (i : Fin (n+1)) : Part (row n) where
  has d := (∀ j, d.app j ≤ i) ∨ ∀ j, i ≤ d.app j
  stable a _ _ h := h.imp (fun r j => r (a.1.app j)) fun r j => r (a.1.app j)

theorem add_early (i : Fin (n+1)) : Attach (spine n) (first i) (early i) (spine i.val) where
  mono _ _ e := Fin.ext (congrArg (@Fin.val (n+1)) e)
  old _ h := .inl h
  new t := .inr (fun j => Nat.le_of_lt_succ (t.app j).isLt)
  hit _ := Iff.rfl
  all t h := by
    rcases h with h|h
    · exact .inl h
    exact .inr ⟨⟨fun j => ⟨(t.app j).val,Nat.lt_succ_of_le (h j)⟩, t.mono⟩,rfl⟩

theorem add_late (i : Fin (n+1)) : Attach (first i) (cut i) (late i) (spine (n-i.val)) where
  mono _ _ e := Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  old t h := by
    rcases h with h|h
    · by_cases g : ∀ j, t.app j ≤ i
      · exact .inl g
      obtain ⟨j,u⟩ := not_forall.mp g
      exact .inr (fun k => by have := h j k; omega)
    exact .inl h
  new t := .inr (fun j => Nat.le_add_right _ (t.app j).val)
  hit t := by
    constructor
    · intro h j k
      rcases h with h|h
      · have a := h j k
        simp only [Delta.comp,late] at a
        omega
      have a := h j
      simp only [Delta.comp,late,Fin.le_def] at a
      omega
    intro h
    left
    intro j k
    have a := h j k
    simp only [Delta.comp,late]
    omega
  all t h := by
    rcases h with h|h
    · exact .inl (.inr h)
    refine .inr ⟨⟨fun j => ⟨(t.app j).val-i.val,by omega⟩,
      fun j k h => Nat.sub_le_sub_right (t.mono j k h) _⟩,Delta.ext ?_⟩
    intro j
    exact Fin.ext (Nat.add_sub_of_le (h j))

theorem cut_exact (d : CSS.Complete X) (i : Fin (n+1)) : Exact X (cut i) :=
  (add_late i).propagate d ((add_early i).propagate d (initial d _) (initial d _)) (initial d _)

end
end WeakUnits.Rezk.Kan.MG.Inner
