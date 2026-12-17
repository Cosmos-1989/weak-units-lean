module
public import WeakUnits.WreathSieves

@[expose] public section

/-! # A map traversing a single column factors through a unique cut -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

theorem constant_iff (f : Hom Y X) (h : f.outer.last = f.outer.first) :
    f = atVertex (X := X) Y f.outer.first (f.outer.bound _ _) := by
  refine Hom.ext (Arrow.ext fun i hi =>
    Nat.le_antisymm (Nat.le_trans (f.outer.high i hi) (Nat.le_of_eq h)) (f.outer.low _ _)) ?_
  intro i j _ k
  exact (Nat.not_lt_of_ge k.1 k.2).elim

theorem hit (f : Hom Y X) (h : f.outer.last ≠ f.outer.first) :
    ∃ i j, Cross f.outer i j := by
  have k : f.outer.first < f.outer.last := Nat.lt_of_le_of_ne f.outer.first_le (Ne.symm h)
  let j : Fin X.len := ⟨f.outer.first,Nat.lt_of_lt_of_le k f.outer.last_le⟩
  obtain ⟨i,_,_,t⟩ := slot_exists (g := f.outer) j 0 Y.len (Nat.zero_le _) (Nat.le_refl _)
    (Nat.le_refl _) k
  exact ⟨i,j,t⟩

def cut (i : Fin m) : Arrow m 1 where
  atV j _ := if j ≤ i.val then 0 else 1
  bound _ _ := by split <;> decide
  mono _ _ _ _ h := by split <;> split <;> omega

theorem cut_at (i : Fin m) : Cross (cut i) i (0 : Fin 1) := by
  unfold Cross
  simp [cut,Nat.not_succ_le_self]

theorem cut_eq (u : Arrow m 1) {i} (h : Cross u i (0 : Fin 1)) : u = cut i := by
  apply Arrow.ext
  intro j hj
  change u.atV j hj = if j ≤ i.val then 0 else 1
  split
  · rename_i a
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (u.mono _ _ _ _ a) h.1)
  rename_i a
  exact Nat.le_antisymm (u.bound _ _) (Nat.le_trans h.2
    (u.mono _ _ _ _ (Nat.lt_of_not_ge a)))

def gate (Y : Shape C) (i : Fin Y.len) : Hom Y (susp (Y.slot i)) where
  outer := cut i
  inner k j h :=
    have t : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    (same_slot (t ▸ h : Cross (cut i) k (0 : Fin 1)) (cut_at i)) ▸ C.unit (Y.slot k)

theorem gate_factor (g : Hom Y (susp x)) {i}
    (u : Cross g.outer i (0 : Fin 1)) :
    mul (gate Y i) (up (g.inner i _ u)) = g := by
  refine Hom.ext (cut_eq g.outer u).symm ?_
  intro k j h l
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : k = i := same_slot l u
  exact (component (gate Y k) (up (g.inner k _ u)) k (0 : Fin 1) (0 : Fin 1)
    (cut_at k) (self _) h).trans (C.left _)

theorem across_edge {j : Fin X.len} {e : C.hom x (X.slot j)} {g : Hom Y (susp x)}
    {i k} (h : Cross (mul g (edge j e)).outer i k) :
    j = k ∧ Cross g.outer i (0 : Fin 1) := by
  obtain ⟨b,t,v⟩ := split_cross (f := g.outer) (g := (edge j e).outer) h
  obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨edge_unique j v,t⟩

theorem edge_value {j : Fin X.len} {e : C.hom x (X.slot j)} {g : Hom Y (susp x)}
    {i} (h : Cross (mul g (edge j e)).outer i j) (u : Cross g.outer i (0 : Fin 1)) :
    (mul g (edge j e)).inner i j h = C.mul (g.inner i (0 : Fin 1) u) e :=
  component g _ i (0 : Fin 1) j u (hit_edge j e) h

end WeakUnits.Theta.Strings
