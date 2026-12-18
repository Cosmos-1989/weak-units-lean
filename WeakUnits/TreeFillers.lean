module
public import WeakUnits.TreePresheaf

@[expose] public section

/-! # Canonical fillers for every lifting problem in the free object -/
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

def cell (g : Admissible a) : Transform (J i).dst (free J X) where
  val _ := ⟨fun v => ⟨plug a v,g.plugged _⟩,fun u v => Subtype.ext (vplug g.toCompatible u v).symm⟩
  natural f t := Subtype.ext (hplug g.toCompatible f t).symm

def boundary (g : Admissible a) : Transform (J i).src (free J X) where
  val _ := ⟨fun t => ⟨a t,g.children t⟩,fun u t => Subtype.ext (g.v u t).symm⟩
  natural f t := Subtype.ext (g.h f t).symm

theorem restrict_cell (g : Admissible a) : (J i).inc.thenMap (cell g) = boundary g :=
  Transform.ext fun _ _ t => Subtype.ext (inside a t)

def childrenOf (f : Transform (J i).src (free J X)) : Input J X i :=
  fun t => ((f.val _).app t).val

theorem valid (f : Transform (J i).src (free J X)) : Admissible (childrenOf f) :=
  ⟨⟨fun u t => congrArg Subtype.val ((f.val _).natural u t).symm,
     fun p t => congrArg Subtype.val (f.natural p t).symm⟩,
    fun t => ((f.val _).app t).property⟩

end Raw

def extend (f : Transform (J i).src (free J X)) : Transform (J i).dst (free J X) :=
  Raw.cell (Raw.valid f)

theorem closed (J : I → Test C) (X : Pre C) (i : I) : Extends (J i).inc (free J X) :=
  fun f => ⟨extend f,Raw.restrict_cell (Raw.valid f)⟩

end
end SmallObject
end WeakUnits.Theta
