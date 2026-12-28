module
public import WeakUnits.BinarySegalAction

@[expose] public section

/-! # A string of length two with prescribed arrows and specified composite -/

namespace WeakUnits.Rezk.Kan.MG.Triangle
open Tamsamani Transfer
noncomputable section
universe u v w z
variable {X Y : Space.{1} 1} {x y t : Object X} {x' y' t' : Object Y}
  {K : Space.{u} 0} {L : Space.{v} 0}

open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}} {a b c : C.Obj}

def objects (a b c : C.Obj) (i : Fin 3) : C.Obj :=
  if i.val = 0 then a else if i.val = 1 then b else c

def arrow (f : C.Hom a b) (g : C.Hom b c) : ∀ {i j : Fin 3}, i ≤ j →
    C.Hom (objects (C := C) a b c i) (objects (C := C) a b c j)
  | 0, 0, _ => C.one a
  | 0, 1, _ => f
  | 0, 2, _ => C.mul f g
  | 1, 0, h => False.elim (by omega)
  | 1, 1, _ => C.one b
  | 1, 2, _ => g
  | 2, 0, h => False.elim (by omega)
  | 2, 1, h => False.elim (by omega)
  | 2, 2, _ => C.one c

def chain (f : C.Hom a b) (g : C.Hom b c) : Chain C 2 where
  point := objects (C := C) a b c
  arrow := arrow (C := C) f g
  unit i := by rcases three i with rfl|rfl|rfl <;> rfl
  law := by
    intro i j k h l
    have d (p : Fin 3) : arrow (C := C) f g (Fin.le_refl p) =
        C.one (objects (C := C) a b c p) := by rcases three p with rfl|rfl|rfl <;> rfl
    by_cases e : i = j
    · subst j
      rw [d i]
      exact C.left _
    by_cases v : j = k
    · subst k
      rw [d j]
      exact C.right _
    have s : ∀ i j k : Fin 3, i ≤ j → j ≤ k → i ≠ j → j ≠ k → i = 0 ∧ j = 1 ∧ k = 2 :=
      by intro i j k _ _ _ _; omega
    obtain ⟨rfl,rfl,rfl⟩ := s i j k h l e v
    rfl

theorem rebuild (u : Chain C 2) :
    chain (C := C) (u.arrow (show (0 : Fin 3) ≤ 1 by decide)) (u.arrow (show (1 : Fin 3) ≤ 2 by decide)) =
      u := by
  apply chain_ext
  · funext i
    rcases three i with rfl|rfl|rfl <;> rfl
  intro i j h
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;> first
    | rfl
    | exact heq_of_eq (u.unit 0).symm
    | exact heq_of_eq (u.unit 1).symm
    | exact heq_of_eq (u.unit 2).symm
    | exact heq_of_eq (u.law (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide))
    | exact False.elim ((by decide : ¬ (1 : Fin 3) ≤ 0) h)
    | exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 0) h)
    | exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 1) h)

end
end WeakUnits.Rezk.Kan.MG.Triangle
