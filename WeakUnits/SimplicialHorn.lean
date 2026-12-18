module
public import WeakUnits.BoundaryLifting
public import WeakUnits.TerminalSlide

@[expose] public section

/-! # Horns in the ordinal description of simplicial sets -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Horn
variable {i j : Nat}

def misses (v : Arrow m n) (j : Nat) := ∀ a ha, v.atV a ha ≠ j

def horn (n i : Nat) : Sub (simplex n) where
  has v := ∃ j, j ≤ n ∧ j ≠ i ∧ misses v j
  stable u _ h := by
    obtain ⟨j,g,l,f⟩ := h
    exact ⟨j,g,l,fun a ha => f _ (u.bound a ha)⟩

theorem includeHorn (n i : Nat) : Below (horn n i) (full _) := fun _ _ => trivial

def Fills (p : Map X Y) := ∀ n i, 0 < n → i ≤ n → Lifts p (includeHorn n i)

def minimum (v : Arrow m n) (i : Nat) : Arrow m n where
  atV a h := min (v.atV a h) i
  bound _ _ := Nat.le_trans (Nat.min_le_left _ _) (v.bound _ _)
  mono a b l r w := by have := v.mono a b l r w; omega

def retract (v : Arrow m n) (t : Arrow m 1) (h : i ≤ n) : Arrow m n where
  atV a l := if t.atV a l = 0 then min (v.atV a l) i else i
  bound a l := by have := v.bound a l; split <;> omega
  mono a b l r w := by
    have := v.mono a b l r w
    have := t.mono a b l r w
    split <;> split <;> omega

def restore (v : Arrow m n) (t : Arrow m 1) (i : Nat) : Arrow m n where
  atV a l := if t.atV a l = 0 then min (v.atV a l) i else v.atV a l
  bound a l := by have := v.bound a l; split <;> omega
  mono a b l r w := by
    have := v.mono a b l r w
    have := t.mono a b l r w
    split <;> split <;> omega

theorem stays {v : Arrow m n} (t : Arrow m 1) (p : (horn n i).has v) (h : i ≤ n) :
    (horn n i).has (retract v t h) ∧ (horn n i).has (restore v t i) := by
  obtain ⟨j,w,k,a⟩ := p
  constructor
  · refine ⟨j,w,k,fun b l => ?_⟩
    have := a b l
    simp only [retract]
    split <;> omega
  refine ⟨j,w,k,fun b l => ?_⟩
  have := a b l
  simp only [restore]
  split <;> omega

theorem land (v : Arrow m n) (h : i ≤ n) (q : 0 < n) :
    (horn n i).has (retract v (const 1 _) h) := by
  refine ⟨if i = 0 then 1 else 0,by split <;> omega,by split <;> omega,fun a b => ?_⟩
  change i ≠ _
  split <;> omega

end Horn
end WeakUnits.Pasting
