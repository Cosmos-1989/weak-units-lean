module
public import WeakUnits.PositiveNormalForms
public import WeakUnits.YonedaLimit

@[expose] public section

/-! # Surjective ordinal maps and their retained slots -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
namespace Ordinal
noncomputable section
variable {l t d : Nat}

abbrev Vtx (n : Nat) := Fin (n+1)

def atVertex (f : Arrow m n) (i : Vtx m) : Vtx n :=
  ⟨f.atV i.val (Nat.le_of_lt_succ i.isLt),Nat.lt_succ_of_le (f.bound _ _)⟩

abbrev Surj (f : Arrow m n) := Function.Surjective (atVertex f)

def arrowOf (f : Vtx m → Vtx n) (h : ∀ i j, i < j → f i < f j) : Arrow m n where
  atV i hi := (f ⟨i,Nat.lt_succ_of_le hi⟩).val
  bound _ _ := Nat.le_of_lt_succ (f _).isLt
  mono i j hi hj l := by
    rcases Nat.eq_or_lt_of_le l with rfl|e
    · exact Nat.le_refl _
    exact Nat.le_of_lt (h _ _ e)

theorem arrowOf_inc (f : Vtx m → Vtx n) (h : ∀ i j, i < j → f i < f j) :
    Increasing (arrowOf f h) := fun _ _ _ _ e => h _ _ e

theorem by_vtx {a b : Arrow m n} (h : ∀ i, atVertex a i = atVertex b i) : a = b :=
  Arrow.ext fun i hi => congrArg Fin.val (h ⟨i,Nat.lt_succ_of_le hi⟩)

theorem monotone (f : Arrow m n) {i j : Vtx m} (h : i ≤ j) : atVertex f i ≤ atVertex f j :=
  f.mono _ _ _ _ h

theorem lt {f : Arrow m n} (h : Increasing f) {i j : Vtx m} (w : i < j) :
    atVertex f i < atVertex f j := h _ _ _ _ w

theorem reflect (f : Arrow m n) {i j : Vtx m} (h : atVertex f i < atVertex f j) : i < j :=
  Nat.lt_of_not_ge (fun w => Nat.not_lt_of_ge (monotone f (i := j) (j := i) w) h)

variable {p : Arrow m n}

theorem occurs_iff : Surj p ↔ ∀ j, j ≤ n → Runs.Occurs p j :=
  ⟨fun h j hj => let ⟨_,e⟩ := h ⟨j,Nat.lt_succ_of_le hj⟩
                 ⟨_,_,congrArg Fin.val e⟩,
    fun h j => let ⟨a,d,e⟩ := h j.val (Nat.le_of_lt_succ j.isLt)
               ⟨⟨a,Nat.lt_succ_of_le d⟩,Fin.ext e⟩⟩

theorem active (h : Surj p) : Support.Ordinal.Active p :=
  ⟨Nat.eq_zero_of_le_zero (Runs.bounds ((occurs_iff.mp h) 0 (Nat.zero_le _))).1,
    Nat.le_antisymm p.last_le (Runs.bounds ((occurs_iff.mp h) n (Nat.le_refl _))).2⟩

theorem short (h : Surj p) (i : Fin m) :
    p.atV (i.val+1) i.isLt ≤ p.atV i.val (Nat.le_of_lt i.isLt) + 1 := by
  apply Nat.le_of_not_gt
  intro e
  exact Runs.skips p i (Nat.lt_succ_self _) e
    (occurs_iff.mp h _ (Nat.le_trans (Nat.le_of_lt e) (p.bound _ i.isLt)))

theorem slot (h : Surj p) {i : Fin m} {j : Fin n} (s : Cross p i j) :
    atVertex p i.castSucc = j.castSucc ∧ atVertex p i.succ = j.succ := by
  have u := short h i
  have a := s.1
  have b := s.2
  exact ⟨Fin.ext (show p.atV i.val _ = j.val by omega),
    Fin.ext (show p.atV (i.val+1) _ = j.val+1 by omega)⟩

theorem unique (h : Surj p) {i : Fin m} {j k : Fin n} (s : Cross p i j) (t : Cross p i k) :
    j = k := Fin.ext (congrArg (@Fin.val (n+1)) ((slot h s).1.symm.trans (slot h t).1))

end
end Ordinal
end Unital

end Positive
end WeakUnits.Theta
