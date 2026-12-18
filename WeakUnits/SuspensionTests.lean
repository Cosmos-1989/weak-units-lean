module
public import WeakUnits.SuspendedPresheaf

@[expose] public section

/-! # Suspension preserves pointwise monomorphisms and the vertical Kan test -/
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

variable (f : Transform P Q)

theorem mono (v : ∀ y n, Function.Injective (@(f.val y).app n)) (Y n) :
    Function.Injective (@((map f).val Y).app n) := by
  rintro (i|⟨j,t⟩) (k|⟨l,s⟩) e
  · exact congrArg Cell.point (Cell.point.inj e)
  · cases e
  · cases e
  obtain ⟨rfl,h⟩ := Cell.slot.inj e
  exact congrArg (Cell.slot _) (v _ _ (eq_of_heq h))

theorem ran (t : (Q.obj (R.slot j)).obj n) :
    ((map f).val R).range.has (m := n) (Cell.slot j t) ↔ (f.val _).range.has t := by
  constructor
  · rintro ⟨i|⟨l,s⟩,e⟩
    · cases e
    obtain ⟨rfl,h⟩ := Cell.slot.inj e
    exact ⟨s,eq_of_heq h⟩
  rintro ⟨t,rfl⟩
  exact ⟨Cell.slot j t,rfl⟩

open Vertical
theorem local_map (h : ∀ y, VerticalTest (f.val y)) (R) :
    VerticalTest ((map f).val R) := by
  intro K Z U kan p
  have enter (j : Fin (Shape.len R)) {n} (t : (product (Q.obj (R.slot j)).asSpace Z).obj n)
      (v : (box (f.val _).range.asPart U).holds t) :
      (box ((map f).val R).range.asPart U).holds (Cell.slot j t.1,t.2) :=
    v.imp_left (ran f _).mpr
  let old (j : Fin (Shape.len R)) : Partial (box (f.val (R.slot j)).range.asPart U) K :=
    ⟨fun t v => p.val _ (enter j t v),fun b t v => p.nat b _ (enter j t v)⟩
  have g (j) := h _ kan (old j)
  let val {n} (t : Cell Q R n) (z : Z.obj n) : K.obj n := match t with
    | .point i => p.val (Cell.point i,z) (.inl ⟨Cell.point i,rfl⟩)
    | .slot j s => (g j).choose (s,z)
  refine ⟨fun t => val t.1 t.2,?_,?_⟩
  · rintro m n u ⟨i|⟨j,t⟩,z⟩
    · exact p.nat u (Cell.point i,z) (.inl ⟨Cell.point i,rfl⟩)
    exact (g j).choose_spec.1 u (t,z)
  rintro n ⟨i|⟨j,t⟩,z⟩ w
  · rfl
  exact (g j).choose_spec.2 (t,z) (w.imp_left (ran f t).mp)
end
end TwoPoints
end Positive
end WeakUnits.Theta
