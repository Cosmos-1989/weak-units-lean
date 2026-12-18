module
public import WeakUnits.TreeFillers

@[expose] public section

/-! # Strict action on trees and its commutation with face operators -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

variable {I : Type} {J : I → Test C} {i : I}

namespace Raw

variable {a : Input J X i} {z : C.Obj}

variable (f : Transform X Y)

def map (f : Transform X Y) : ∀ {x n}, Raw J X x n → Raw J Y x n
  | x, _, .old t => .old ((f.val x).app t)
  | _, _, .add i a t h => .add i (fun u => map f (a u)) t h

def change (a : Input J X i) : Input J Y i := fun t => map f (a t)

theorem plug_map (a : Input J X i) (t : ((J i).dst.obj x).obj n) :
    map f (plug a t) = plug (change f a) t := by
  by_cases h : (J i).Old t
  · obtain ⟨v,rfl⟩ := h
    rw [inside,inside]
    rfl
  rw [outside a t h,outside _ t h]
  rfl

theorem vert_map (u : Arrow m n) (v : Raw J X x n) :
    map f (vert u v) = vert u (map f v) := by
  cases v with
  | old t => exact congrArg old ((f.val x).natural u t)
  | add _ _ _ _ => exact plug_map _ _ _

theorem horiz_map (u : C.hom x y) (v : Raw J X y n) :
    map f (horiz u v) = horiz u (map f v) := by
  cases v with
  | old t => exact congrArg old (f.natural u t)
  | add _ _ _ _ => exact plug_map _ _ _

theorem change_compatible (h : Compatible a) : Compatible (change f a) where
  v u t := (vert_map _ _ _).symm.trans (congrArg (map f) (h.v u t))
  h u t := (horiz_map _ _ _).symm.trans (congrArg (map f) (h.h u t))

theorem Good.map_valid {v : Raw J X x n} (g : Good v) : Good (map f v) := by
  induction g with
  | old t => exact .old _
  | add _ b t h ih => exact .add ih (change_compatible f b) t h

end Raw
end
end SmallObject
end WeakUnits.Theta
