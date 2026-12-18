module
public import WeakUnits.FibreLinks

@[expose] public section

/-! # Transport on paths and triangles of a thin category -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {B : Thin} {x y z : B.Obj}

def pair (p : B.le x y) : Simplex B 1 where
  app i := if (i : Fin 2).val = 0 then x else y
  mono := by
    intro i j h
    change (i : Fin 2).val ≤ (j : Fin 2).val at h
    split <;> split <;> first | exact B.refl _ | exact p | omega

def triple (p : B.le x y) (q : B.le y z) : Simplex B 2 where
  app i := if (i : Fin 3).val = 0 then x else if i.val = 1 then y else z
  mono := by
    intro i j h
    change (i : Fin 3).val ≤ (j : Fin 3).val at h
    repeat' first | split
    all_goals first | exact B.refl _ | exact p | exact q | exact B.trans p q | omega

def side {m} (i j : Fin (m+1)) (h : i ≤ j) : Op 1 m :=
  pair (B := ordinal m) h

theorem read_pair (s : Simplex B n) (i j : Fin (n+1)) (h : i ≤ j) :
    thenMap (side i j h) s = pair (s.mono (x := i) (y := j) h) := by
  apply map_eq
  intro k
  change s.app (if (k : Fin 2).val = 0 then i else j) =
    if k.val = 0 then s.app i else s.app j
  by_cases e : (k : Fin 2).val = 0 <;> simp [e]

theorem read_constant (s : Simplex B n) (i : Fin (n+1)) :
    thenMap (vertex i) s = constant _ (s.app i) := rfl

abbrev E {i j : Fin (n+1)} (p : i ≤ j) := side i j p

theorem pair_self (x : B.Obj) :
    pair (B.refl x) = constant _ x := by
  apply map_eq
  intro k
  simp [pair,constant]

theorem pair_const (d : Bool) :
    pair (interval.refl d) = endpoint 1 d := pair_self (B := interval) d

theorem tri (p : B.le x y) (q : B.le y z) :
    thenMap (side (m := 2) 0 1 (by decide)) (triple p q) = pair p ∧
    thenMap (side (m := 2) 1 2 (by decide)) (triple p q) = pair q ∧
    thenMap (side (m := 2) 0 2 (by decide)) (triple p q) = pair (B.trans p q) :=
  by rw [read_pair,read_pair,read_pair]; exact ⟨rfl,rfl,rfl⟩
end Covering
end WeakUnits.Join
