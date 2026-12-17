module
public import WeakUnits.StationaryPaths

@[expose] public section

/-! # Assembling finitely many homotopies of independent coordinates -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B R : Simp}

namespace Over
variable {P Q T D : Over Z} {a : Hom P Q} {b : Hom Q T}

namespace Rel

variable {E : Fin n → Simp}
abbrev Tuple (E : Fin n → Simp) := ∀ i, Map (E i) (E i)

def replace (f : Tuple E) (i : Fin n) (a : Map (E i) (E i)) (j : Fin n) :
    Map (E j) (E j) := if h : i = j then h ▸ a else f j

def stage (f g : Tuple E) (k) (i : Fin n) := if i.val < k then g i else f i

variable {U : Sub P.space} {f g : Tuple E} (R : Tuple E → Hom P Q)
    (d : ∀ {f g : Tuple E}, (∀ i, Homotopy (f i) (g i)) → Rel U (R f) (R g))

include d in
theorem component (f : Tuple E) (i : Fin n) {a b : Map (E i) (E i)} (h : Homotopic a b) :
    Rel U (R (replace f i a)) (R (replace f i b)) := by
  induction h with
  | step p =>
    apply d
    intro j
    by_cases e : i = j
    · subst j
      simp only [replace,dite_true]
      exact p
    simp only [replace,dite_eq_right e]
    exact ⟨fun x _ => (f j).app x,fun u x _ => (f j).natural u x,fun _ => rfl,fun _ => rfl⟩
  | symm _ h => exact .symm h
  | trans _ _ h t => exact .trans h t

include d in
theorem simultaneous (h : ∀ i, Homotopic (f i) (g i)) : Rel U (R f) (R g) := by
  have go (k : Nat) (l : k ≤ n) : Rel U (R f) (R (stage f g k)) := by
    induction k with
    | zero =>
      have e : stage f g 0 = f := funext fun i => ite_eq_right (Nat.not_lt_zero _)
      rw [e]
      exact .refl _ _
    | succ k ih =>
      let i : Fin n := ⟨k,l⟩
      have m := component R d (stage f g k) i (h i)
      have left : replace (stage f g k) i (f i) = stage f g k := by
        funext j
        by_cases e : i = j
        · subst j; simp [replace,stage,i]
        exact dite_eq_right e
      have right : replace (stage f g k) i (g i) = stage f g (k+1) := by
        funext j
        by_cases e : i = j
        · subst j; simp [replace,stage,i]
        have u : k ≠ j.val := fun p => e (Fin.ext p)
        simp only [replace,dite_eq_right e,stage,show j.val < k + 1 ↔ j.val < k by omega]
      rw [left,right] at m
      exact (ih (by omega)).trans m
  have e : stage f g n = g := funext fun i => ite_eq_left i.isLt
  exact e ▸ go n (Nat.le_refl _)

end Rel

end Over
end WeakUnits.Pasting
