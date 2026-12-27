module
public import WeakUnits.CutBlocks

@[expose] public section

/-! # Refinement is the unique monotone surjection of block indices -/

namespace WeakUnits.Cutting
open Join Orders CutMaps
noncomputable section
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop} {n m l : Nat}

namespace Ranked
variable {A B D : Ranked R P}

/-- The finer partition can separate tied events and cannot reorder
events that already belong to distinct blocks. -/
def Refines (A B : Ranked R P) : Prop :=
  ∀ x y, (A.block x).val < (A.block y).val → (B.block x).val < (B.block y).val

theorem Refines.weak (h : Refines A B) {x y} (e : (B.block x).val ≤ (B.block y).val) :
    (A.block x).val ≤ (A.block y).val :=
  Nat.le_of_not_lt fun k => Nat.not_lt_of_le e (h y x k)

theorem Refines.lower (h : Refines A B) (x) : (A.block x).val ≤ (B.block x).val := by
  generalize e : (A.block x).val = i
  induction i generalizing x with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have l : i < A.size := by have := (A.block x).isLt; omega
    obtain ⟨y,ey⟩ := A.onto ⟨i,l⟩
    have k : (A.block y).val = i := congrArg Fin.val ey
    exact Nat.lt_of_le_of_lt (ih y k) (h y x (by omega))

theorem Refines.size_le (h : Refines A B) : A.size ≤ B.size := by
  apply Nat.le_of_not_lt
  intro e
  obtain ⟨x,hx⟩ := A.onto ⟨B.size,e⟩
  have v : (A.block x).val = B.size := congrArg Fin.val hx
  exact Nat.lt_irrefl _ (v ▸ Nat.lt_of_le_of_lt (h.lower x) (B.block x).isLt)

theorem ext {A B : Ranked R P} (e : A.size = B.size)
    (h : ∀ x, (A.block x).val = (B.block x).val) : A = B := by
  cases A with | mk n u a b =>
    cases B with | mk m v c d =>
      change n = m at e
      subst m
      obtain rfl : u = v := funext fun x => Fin.ext (h x)
      rfl

theorem Refines.antisymm (h : Refines A B) (k : Refines B A) : A = B :=
  ext (Nat.le_antisymm h.size_le k.size_le) fun x => Nat.le_antisymm (h.lower x) (k.lower x)

def category (R : E → E → Prop) (P : E → Prop) : Thin where
  Obj := Ranked R P
  le := Refines
  refl _ _ _ := id
  trans h k x y e := k _ _ (h x y e)

def collapse (A B : Ranked R P) (j : Fin B.size) : Fin A.size :=
  A.block (B.onto j).choose

theorem Refines.collapse_block (h : Refines A B) (x : Subtype P) :
    collapse A B (B.block x) = A.block x := by
  have e := (B.onto (B.block x)).choose_spec
  exact Fin.ext (Nat.le_antisymm (h.weak (Nat.le_of_eq (congrArg Fin.val e)))
    (h.weak (Nat.le_of_eq (congrArg Fin.val e.symm))))

theorem Refines.surjective (h : Refines A B) : Function.Surjective (collapse A B) := by
  intro i
  obtain ⟨x,rfl⟩ := A.onto i
  exact ⟨B.block x,h.collapse_block x⟩

theorem Refines.increasing (h : Refines A B) (i j : Fin B.size) (e : i ≤ j) :
    collapse A B i ≤ collapse A B j := by
  apply h.weak
  rw [(B.onto i).choose_spec,(B.onto j).choose_spec]
  exact e

theorem collapse_unique {q : Fin B.size → Fin A.size}
    (h : ∀ x, q (B.block x) = A.block x) : q = collapse A B := by
  funext i
  exact (congrArg q (B.onto i).choose_spec.symm).trans (h _)

theorem by_surjection :
    Refines A B ↔ ∃ q : Fin B.size → Fin A.size, Function.Surjective q ∧
      (∀ i j, i ≤ j → q i ≤ q j) ∧ ∀ x, q (B.block x) = A.block x := by
  refine ⟨fun h => ⟨_,h.surjective,h.increasing,h.collapse_block⟩,?_⟩
  rintro ⟨q,_,e,w⟩ x y h
  apply Nat.lt_of_not_ge
  intro k
  have v := e (B.block y) (B.block x) k
  rw [w,w] at v
  exact Nat.not_lt_of_le v h

end Ranked
end
end WeakUnits.Cutting
