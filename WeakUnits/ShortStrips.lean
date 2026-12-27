module
public import WeakUnits.DivisionOrder
public import WeakUnits.OrdinalInsertion

@[expose] public section

/-! # Building actual strips of two and three composable rows -/

namespace WeakUnits.Cells.Plane.Panel.Short
open Native Band Insertion
open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z p q w : Tile G}
noncomputable section

abbrev two := (Profile.disk 0).copies 2 (by decide)
abbrev three := (Profile.disk 0).copies 3 (by decide)

theorem pair_exists (h : Vt x y p) : ∃ s : Strip G two.shape,
    boxes s (0 : Fin 2) = x ∧ boxes s (1 : Fin 2) = y := by
  let f : Fin 2 → Tile G := fun i => if i.val = 0 then x else y
  have e : Linked (N := Band.last G) (X := two.outer) f := by
    intro k t
    change k+1 < 2 at t
    obtain rfl : k = 0 := by omega
    exact h.vertical.2.1
  obtain ⟨s,r⟩ := Band.build (N := Band.last G) (X := two.outer) two.positive f e
  exact ⟨s,r (0 : Fin 2),r (1 : Fin 2)⟩

theorem triple_exists (h : Vt x y p) (k : Vt y z q) : ∃ s : Strip G three.shape,
    boxes s (0 : Fin 3) = x ∧ boxes s (1 : Fin 3) = y ∧ boxes s (2 : Fin 3) = z := by
  let f : Fin 3 → Tile G := fun i => if i.val = 0 then x else if i.val = 1 then y else z
  have e : Linked (N := Band.last G) (X := three.outer) f := by
    intro i t
    change i+1 < 3 at t
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact h.vertical.2.1
    exact k.vertical.2.1
  obtain ⟨s,r⟩ := Band.build (N := Band.last G) (X := three.outer) three.positive f e
  exact ⟨s,r (0 : Fin 3),r (1 : Fin 3),r (2 : Fin 3)⟩

abbrev pair (h : Vt x y p) := (pair_exists h).choose
abbrev triple (h : Vt x y p) (k : Vt y z q) := (triple_exists h k).choose

theorem block {X : (theta 1).Obj} (s : Strip G X) {i : Nat}
    (b : i+2 ≤ Shape.len X)
    (e : boxes s ⟨i,Nat.lt_of_succ_lt b⟩ = x)
    (f : boxes s ⟨i+1,b⟩ = y) (h : Vt x y p) :
    portion s (by omega : i < i+2) b = p := by
  have t := portion_last s (Nat.lt_succ_self i) b
  rw [portion_one,e,f] at t
  exact t.unique h


theorem pair_value (h : Vt x y p) : result two (pair h) = p :=
  block _ (i := 0) (Nat.le_refl 2) (pair_exists h).choose_spec.1
    (pair_exists h).choose_spec.2 h

theorem triple_value (h : Vt x y p) (k : Vt y z q) (g : Vt p z w) :
    result three (triple h k) = w := by
  have e := (triple_exists h k).choose_spec
  have v := portion_last (triple h k) (by decide : 0 < 2) (Nat.le_refl 3)
  rw (config := {transparency := .default}) [block (triple h k) (i := 0) (by decide) e.1 e.2.1 h,e.2.2] at v
  exact v.unique g

def binary (h : Vt x y w) : Division w :=
  ⟨two,(by decide : 1 < 2),pair h,pair_value h⟩

def ternary (h : Vt x y p) (k : Vt y z q) (g : Vt p z w) : Division w :=
  ⟨three,(by decide : 1 < 3),triple h k,triple_value h k g⟩

end
end WeakUnits.Cells.Plane.Panel.Short
