module
public import WeakUnits.VertexEnumeration

@[expose] public section

/-! # Inserting extra copies at each vertex of a compressed string -/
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

variable {p : Arrow m n} {q : Arrow k l} {r : Arrow t d}

theorem group_le (p : Arrow m n) {x y : Copies m n} (h : key p x ≤ key p y) :
    group p x ≤ group p y := Nat.le_of_not_gt (fun u =>
  Nat.not_lt_of_ge h (earlier p (x := y) (y := x) u))

theorem lex (p : Arrow m n) (x y : Copies m n) :
    key p x < key p y ↔ group p x < group p y ∨
      (group p x = group p y ∧ position x < position y) := by
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le (group_le p (Nat.le_of_lt h)) with g|g
    · have e : group p x = group p y := Fin.ext g
      right
      unfold key at h
      rw [e] at h
      exact ⟨e,Nat.lt_of_add_lt_add_left h⟩
    exact .inl g
  rintro (h|⟨h,g⟩)
  · exact earlier p h
  unfold key
  rw [h]
  exact Nat.add_lt_add_left g _

abbrev size (p : Arrow m n) := (order p).size
abbrev put (p : Arrow m n) := (order p).rank

theorem old_rise (p : Arrow m n) (i j : Vtx m) (h : i < j) :
    put p (.inl i) < put p (.inl j) := by
  apply ((order p).order _ _).mpr
  apply (lex p _ _).mpr
  rcases Nat.eq_or_lt_of_le (monotone p (Fin.le_of_lt h)) with e|e
  · exact .inr ⟨Fin.ext e,Nat.succ_lt_succ h⟩
  exact .inl e

def old (p : Arrow m n) : Arrow m (size p) :=
  arrowOf (fun i => put p (.inl i)) (old_rise p)

theorem fresh_rise (p : Arrow m n) (i j : Vtx n) (h : i < j) :
    put p (.inr i) < put p (.inr j) := ((order p).order _ _).mpr (earlier p h)

def fresh (p : Arrow m n) : Arrow n (size p) :=
  arrowOf (fun i => put p (.inr i)) (fresh_rise p)

theorem old_inc (p : Arrow m n) : Increasing (old p) := arrowOf_inc _ _
theorem fresh_inc (p : Arrow m n) : Increasing (fresh p) := arrowOf_inc _ _

def down (p : Arrow m n) : Arrow (size p) n where
  atV i hi := (group p ((order p).decode ⟨i,Nat.lt_succ_of_le hi⟩)).val
  bound _ _ := Nat.le_of_lt_succ (group p _).isLt
  mono i j hi hj h := by
    apply group_le
    rcases Nat.eq_or_lt_of_le h with rfl|g
    · exact Nat.le_refl _
    apply Nat.le_of_lt
    apply ((order p).order _ _).mp
    rw [(order p).right,(order p).right]
    exact g

theorem down_at (p : Arrow m n) (x : Copies m n) :
    atVertex (down p) (put p x) = group p x :=
  congrArg (group p) ((order p).left x)

theorem down_old (p : Arrow m n) : (old p).comp (down p) = p :=
  by_vtx fun i => down_at p (.inl i)

theorem down_fresh (p : Arrow m n) : (fresh p).comp (down p) = Arrow.ident _ :=
  by_vtx fun i => down_at p (.inr i)

theorem surj (p : Arrow m n) : Surj (down p) :=
  fun i => ⟨_,down_at p (.inr i)⟩

end
end Ordinal
end Unital

end Positive
end WeakUnits.Theta
