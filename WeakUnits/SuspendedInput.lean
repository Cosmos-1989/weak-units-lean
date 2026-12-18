module
public import WeakUnits.ArrowFamilies

@[expose] public section

/-! # Suspending a presheaf adds two endpoints and one copy in each traversed column -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace TwoPoints
noncomputable section
variable {P Q : Pre C} {R T U : Shape C} {i : Fin 2} {j : Fin R.len}

inductive Cell (P : Pre C) (R : Shape C) (m : Nat)
  | point (i : Fin 2)
  | slot (j : Fin R.len) (t : (P.obj (R.slot j)).obj m)

abbrev side (x : C.Obj) (i : Fin 2) := vertex (susp x) i.val (Nat.le_of_lt_succ i.isLt)
abbrev stop (R : Shape C) (x : C.Obj) (i : Fin 2) :=
  mul ((wreath C).last R) (side x i)

theorem either (f : Hom R (susp x)) :
    (∃ i, stop R x i = f) ∨ ∃ (j : Fin R.len) (a : C.hom (R.slot j) x), mul (gate R j) (up a) = f := by
  by_cases l : f.outer.last = f.outer.first
  · exact .inl ⟨⟨f.outer.first,Nat.lt_succ_of_le (f.outer.bound 0 (Nat.zero_le _))⟩,
      (constant_iff f l).symm⟩
  obtain ⟨j,t,h⟩ := hit f l
  obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact .inr ⟨j,_,gate_factor f h⟩

theorem gate_inner (j : Fin R.len) (a : C.hom (R.slot j) x) :
    (mul (gate R j) (up a)).inner j (0 : Fin 1) (cut_at j) = a :=
  (component _ _ _ (0 : Fin 1) _ (cut_at j) (self _) _).trans (C.left _)

theorem gate_ne (i : Fin 2) (j : Fin R.len) (a : C.hom (R.slot j) x) :
    stop R x i ≠ mul (gate R j) (up a) := by
  intro h
  have k : Cross (stop R x i).outer j (0 : Fin 1) := by rw [h]; exact cut_at _
  exact (Nat.not_lt_of_ge k.1 k.2).elim

def Reads (P : Pre C) (f : Hom R (susp x)) (t : (P.obj x).obj n) (z : Cell P R n) :=
  (∃ i, stop R x i = f ∧ z = .point i) ∨
   ∃ (j : Fin R.len) (a : C.hom (R.slot j) x), mul (gate R j) (up a) = f ∧
     z = .slot j ((P.act a).app t)

theorem reads (f : Hom R (susp x)) (t : (P.obj x).obj n) : ∃ v, Reads P f t v := by
  rcases either f with ⟨i,rfl⟩|⟨j,a,rfl⟩
  · exact ⟨_,.inl ⟨i,rfl,rfl⟩⟩
  exact ⟨_,.inr ⟨j,a,rfl,rfl⟩⟩

theorem gate_unique {u v : C.hom (R.slot j) x}
    (h : mul (gate R j) (up u) = mul (gate R j) (up v)) : u = v := by
  refine (gate_inner _ _).symm.trans (Eq.trans ?_ (gate_inner _ _))
  have eq (f g : Hom R (susp x)) (l : f = g) (p q) :
      f.inner j (0 : Fin 1) p = g.inner j (0 : Fin 1) q := by cases l; rfl
  exact eq _ _ h _ _
end
end TwoPoints
end Positive
end WeakUnits.Theta
