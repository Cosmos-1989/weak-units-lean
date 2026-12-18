module
public import WeakUnits.CellTrees

@[expose] public section

/-! # Validity and naturality under the two kinds of restriction -/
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

structure Admissible (a : Input J X i) : Prop extends Compatible a where
  children : ∀ {x n} (t : ((J i).src.obj x).obj n), Good (a t)

theorem vplug (g : Compatible a) (u : Arrow m n) (t : ((J i).dst.obj x).obj n) :
    vert u (plug a t) = plug a (((J i).dst.obj x).act u t) := by
  by_cases h : (J i).Old t
  · obtain ⟨w,rfl⟩ := h
    rw [inside,g.v,← ((J i).inc.val x).natural,inside]
  rw [outside a t h]
  rfl

theorem hplug (g : Compatible a) (f : C.hom x y) (t : ((J i).dst.obj y).obj n) :
    horiz f (plug a t) = plug a (((J i).dst.act f).app t) := by
  by_cases h : (J i).Old t
  · obtain ⟨w,rfl⟩ := h
    rw [inside,g.h,← (J i).inc.natural,inside]
  rw [outside a t h]
  rfl

theorem Admissible.plugged (g : Admissible a) (t : ((J i).dst.obj x).obj n) :
    Good (plug a t) := by
  by_cases h : (J i).Old t
  · obtain ⟨w,rfl⟩ := h
    rw [inside]
    exact g.children _
  rw [outside a t h]
  exact .add g.children g.toCompatible _ _

theorem Good.vertical {v : Raw J X x n} (g : Good v) (u : Arrow m n) : Good (vert u v) := by
  cases g with
  | old _ => exact .old _
  | add k b t _ => exact Admissible.plugged ⟨b,k⟩ _

theorem Good.horizontal {v : Raw J X y n} (g : Good v) (u : C.hom x y) :
    Good (horiz u v) := by
  cases g with
  | old _ => exact .old _
  | add k b t _ => exact Admissible.plugged ⟨b,k⟩ _

end Raw
end
end SmallObject
end WeakUnits.Theta
