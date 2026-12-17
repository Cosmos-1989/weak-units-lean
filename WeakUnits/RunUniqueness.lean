module
public import WeakUnits.RunEnumeration

@[expose] public section

/-! # Uniqueness of an increasing enumeration and its endpoint factorization -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

namespace Runs
variable {l : Nat} {f : Arrow m n} {r : Arrow k n} {u : Arrow m k}

theorem growth (h : Increasing f) (i hi) : i ≤ f.atV i hi := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.lt_of_le_of_lt (ih (Nat.le_of_succ_le hi))
      (h i _ _ hi (Nat.lt_succ_self _))

theorem size (h : Increasing f) : m ≤ n :=
  Nat.le_trans (growth h _ (Nat.le_refl _)) f.last_le

theorem rigid {a : Arrow m m} (h : Increasing a) : a = Arrow.ident _ := by
  have q (i) (hi : i ≤ m) : a.atV i hi ≤ i := by
    suffices ∀ d j hj, j + d = m → a.atV j hj ≤ j from this (m-i) i hi (by omega)
    intro d
    induction d with
    | zero => intro j hj e; exact Nat.le_trans (a.bound _ _) (Nat.le_of_eq e.symm)
    | succ d ih =>
      intro j hj e
      have l : j+1 ≤ m := by omega
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (h _ _ hj l (Nat.lt_succ_self _))
        (ih _ l (by omega)))
  exact Arrow.ext fun i hi => Nat.le_antisymm (q _ _) (growth h i hi)

theorem le (a : Increasing f) (b : Increasing r) (e : ∀ i, Occurs f i → Occurs r i) : m ≤ k := by
  obtain ⟨g,rfl⟩ := along b e
  exact size (Increasing.cancel a)

theorem unique (a : Increasing f) (b : Increasing r) (e : ∀ i, Occurs f i ↔ Occurs r i) :
    m = k ∧ HEq f r := by
  have q := Nat.le_antisymm (le a b (fun i => (e i).mp)) (le b a (fun i => (e i).mpr))
  subst k
  obtain ⟨g,rfl⟩ := along b (f := f) (fun i => (e i).mp)
  obtain rfl := rigid (Increasing.cancel a)
  exact ⟨rfl,HEq.rfl⟩

theorem active (p : Increasing r)
    (q : ∀ i, Occurs r i → (u.comp r).first ≤ i ∧ i ≤ (u.comp r).last) :
    Support.Ordinal.Active u := by
  have a := (q _ (occurs r 0 (Nat.zero_le _))).1
  have b := (q _ (occurs r k (Nat.le_refl _))).2
  exact ⟨p.mono (hi := u.bound 0 (Nat.zero_le _)) (hj := Nat.zero_le _)
    (Nat.le_antisymm a (r.low _ _)),p.mono (hi := u.bound _ (Nat.le_refl _)) (hj := Nat.le_refl _)
    (Nat.le_antisymm (r.high _ _) b)⟩

end Runs
end Positive
end WeakUnits.Theta
