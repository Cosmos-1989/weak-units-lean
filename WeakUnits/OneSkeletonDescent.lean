module
public import WeakUnits.OneSkeletonCuts

@[expose] public section

/-! # Descent of squares from generators with compatible degeneracies -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

variable {x y : Chain C 1} {i j : Delta m 1}

theorem read_back {s : Delta 1 m} (e : x.pull i = y.pull j) (u : s.comp i = Delta.ident 1)
    : x = y.pull (s.comp j) := by
  have p : x.pull (s.comp i) = y.pull (s.comp j) := congrArg (fun z => z.pull s) e
  rw [u] at p
  exact p

theorem idle (e : x.pull i = y.pull j) (h : Full i) (b : ¬ (i = j ∧ x = y)) (a : Fin 2) :
    x.pull (const 1 a) = x := by
  have n : i ≠ j := by
    rintro rfl
    have t := on_pair i _ _ (Fin.zero_le _) h.1 h.2
    exact b ⟨rfl,(read_back e t).trans (congrArg y.pull t)⟩
  obtain ⟨s,t,u,v⟩ := separate h n
  have l := (read_back e u).trans (congrArg y.pull v)
  rw [l]
  rfl

structure Squares (C : Relative.{1,0}) (X : Space.{1} 1) where
  value : Chain C 1 → X.pt edge 1
  compatible : ∀ x a, value (x.pull (const 1 a)) =
    X.res (op (const 1 a)) (Delta.ident 1) (value x)

def first (m : Nat) : Delta 1 m := (Delta.drop 1).comp (Delta.point 0)

variable (g : Squares C X)

theorem Squares.reduce (e : x.pull i = y.pull j) (b : ¬ (i = j ∧ x = y)) (t : Delta k 1) :
    X.res (op i) t (g.value x) =
      X.res (op (const m 0)) t (g.value ((x.pull i).pull (first m))) := by
  change _ = X.res _ _ (g.value (x.pull (const 1 (i.app 0))))
  rw [g.compatible,X.comp]
  change _ = X.res (op (const m (i.app 0))) t (g.value x)
  rcases dichotomy i with h|h
  · have r := g.compatible x (i.app 0)
    rw [idle e h b] at r
    exact (congrArg (X.res (op i) t) r).trans (X.comp _ _ _ _ _)
  exact congrArg (fun u => X.res (op u) t (g.value x)) h

theorem Squares.descend (e : x.pull i = y.pull j) (t : Delta k 1) :
    X.res (op i) t (g.value x) = X.res (op j) t (g.value y) := by
  by_cases b : i = j ∧ x = y
  · rcases b with ⟨rfl,rfl⟩
    rfl
  rw [g.reduce e b t,g.reduce e.symm (fun h => b ⟨h.1.symm,h.2.symm⟩) t,e]

end Edges
end
end WeakUnits.Rezk.Kan.MG
