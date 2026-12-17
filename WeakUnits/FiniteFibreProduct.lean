module
public import WeakUnits.FibreProduct

@[expose] public section

/-! # Finite products of fibrewise homotopy equivalences over prescribed endpoints -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B R : Simp}

namespace Over
variable {P Q T D : Over Z} {a : Hom P Q} {b : Hom Q T}

namespace Path
def stationary (f : Hom P Q) : Path f f :=
  ⟨⟨fun t _ => f.map.app t,fun u t _ => f.map.natural u t,fun _ => rfl,fun _ => rfl⟩,
    fun t _ => f.base t⟩
end Path

namespace Fields
variable {F G H : Fin n → Over Z} (r : Fin n → Map X Z)

def set (f : ∀ i, Hom (F i) (G i)) (i : Fin n) (a : Hom (F i) (G i))
    (j : Fin n) : Hom (F j) (G j) :=
  if h : i = j then h ▸ a else f j

theorem single (f : ∀ i, Hom (F i) (G i)) (i : Fin n) {a b : Hom (F i) (G i)}
    (h : Zigzag a b) : Zigzag (map r (set f i a)) (map r (set f i b)) := by
  induction h with
  | step p =>
    apply Zigzag.step
    apply path
    intro j
    by_cases e : i = j
    · subst j
      simp only [set,dite_true]
      exact p
    simp only [set,dite_eq_right e]
    exact Path.stationary _
  | symm _ h => exact .symm h
  | trans _ _ h t => exact .trans h t

def splice (f g : ∀ i, Hom (F i) (G i)) (k) (i : Fin n) := if i.val < k then g i else f i

theorem all {f g : ∀ i, Hom (F i) (G i)} (h : ∀ i, Zigzag (f i) (g i)) :
    Zigzag (map r f) (map r g) := by
  have go (k : Nat) (l : k ≤ n) : Zigzag (map r f) (map r (splice f g k)) := by
    induction k with
    | zero =>
      have e : splice f g 0 = f := funext fun i => ite_eq_right (Nat.not_lt_zero _)
      rw [e]
      exact .refl _
    | succ k ih =>
      let i : Fin n := ⟨k,l⟩
      have m := single r (splice f g k) i (h i)
      have left : set (splice f g k) i (f i) = splice f g k := by
        funext j
        by_cases e : i = j
        · subst j; simp [set,splice,i]
        exact dite_eq_right e
      have right : set (splice f g k) i (g i) = splice f g (k+1) := by
        funext j
        by_cases e : i = j
        · subst j; simp [set,splice,i]
        have u : k ≠ j.val := fun p => e (Fin.ext p)
        simp only [set,dite_eq_right e,splice,show j.val < k + 1 ↔ j.val < k by omega]
      rw [left,right] at m
      exact (ih (by omega)).trans m
  have e : splice f g n = g := funext fun i => ite_eq_left i.isLt
  exact e ▸ go n (Nat.le_refl _)

theorem equiv {f : ∀ i, Hom (F i) (G i)} (h : ∀ i, Equiv (f i)) : Equiv (map r f) := by
  let g := fun i => (h i).choose
  exact ⟨map r g,all r (f := fun i => (f i).seq (g i)) (g := fun i => ident _)
    (fun i => (h i).choose_spec.1),all r (f := fun i => (g i).seq (f i)) (g := fun i => ident _)
      (fun i => (h i).choose_spec.2)⟩

end Fields
end Over
end WeakUnits.Pasting
