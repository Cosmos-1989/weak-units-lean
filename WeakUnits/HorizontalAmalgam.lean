module
public import WeakUnits.DeterminedByColumns

@[expose] public section

/-! # Concatenating two column maps at a common vertex -/

namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath Rect
open Pasting (Arrow)
noncomputable section

namespace Joining
variable {C : Cat} {W : Wide C} {o x y z : C.Obj}
    {l r : C.hom o x} {p q : C.hom x y} {X Y : Shape C}

theorem joined_columns (f g : Hom (susp x) Y)
    (e : mul (target x) f = mul (source x) g) :
    ∃ b : Hom (block 2 x) Y, mul (Strings.column (block 2 x) (0 : Fin 2)) b = f ∧
      mul (Strings.column (block 2 x) (1 : Fin 2)) b = g := by
  have u : f.outer.last = g.outer.first :=
    congrArg (fun h : Hom (pt C) Y => h.outer.first) e
  let a := Strings.triangle f.outer.first f.outer.last g.outer.last
    (f.outer.low _ _) (Nat.le_trans (Nat.le_of_eq u) (g.outer.low _ _)) (g.outer.bound _ _)
  have s (j : Fin Y.len) (h : Cross a 1 j) : Cross g.outer (0 : Fin 1) j :=
    ⟨Nat.le_trans (Nat.le_of_eq u.symm) h.1,h.2⟩
  let b : Hom (block 2 x) Y := ⟨a,fun i => Fin.cases
    (motive := fun i : Fin 2 => ∀ j, Cross a i j → C.hom x (Y.slot j))
    (fun j h => f.inner (0 : Fin 1) j h)
    (fun k => Fin.cases
      (motive := fun k : Fin 1 => ∀ j, Cross a k.succ j → C.hom x (Y.slot j))
      (fun j h => g.inner (0 : Fin 1) j (s j h)) (fun t => Fin.elim0 t) k) i⟩
  refine ⟨b,Hom.ext (arrow_ext rfl rfl) ?_,Hom.ext (arrow_ext u rfl) ?_⟩
  · intro i j h k
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact read_column b (0 : Fin 2) j h
  intro i j h k
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact read_column b (1 : Fin 2) j h

private theorem pair_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  refine Fin.cases (.inl rfl) (fun j => ?_) i
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact .inr rfl

theorem horizontal (W : Wide C) (x : C.Obj) :
    Amalgam W.step (target x) (source x) (Strings.column (block 2 x) (0 : Fin 2)) (Strings.column (block 2 x) (1 : Fin 2)) where
  comm := point_one rfl
  glued := by
    intro Y f g e
    obtain ⟨b,rfl,rfl⟩ := joined_columns f g e
    refine ⟨b,rfl,rfl,fun u v => positive_of_columns b ?_⟩
    intro i
    rcases pair_cases i with rfl|rfl
    · exact u
    exact v
  ext := by
    intro Y f g e t
    refine by_columns (Nat.zero_lt_succ _) ?_
    intro i
    rcases pair_cases i with rfl|rfl
    · exact e
    exact t

end Joining
end
end WeakUnits.Theta.Positive
