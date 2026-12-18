module
public import WeakUnits.TreeMaps
public import WeakUnits.FixedNatural

@[expose] public section

/-! # The free filling functor with its natural monomorphism -/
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

theorem map_id (t : Raw J X x n) : map (Transform.id _) t = t := by
  induction t with
  | old _ => rfl
  | @add x n i a t h ih =>
    exact congrArg (fun b : Input J X i => Raw.add i b t h)
      (funext fun _ => funext fun _ => funext ih)

theorem map_seq (f : Transform X Y) (g : Transform Y T) (t : Raw J X x n) :
    map (f.thenMap g) t = map g (map f t) := by
  induction t with
  | old _ => rfl
  | @add x n i a t h ih =>
    exact congrArg (fun b : Input J T i => Raw.add i b t h)
      (funext fun _ => funext fun _ => funext ih)

end Raw

def map (J : I → Test C) (f : Transform X Y) : Transform (free J X) (free J Y) where
  val _ := ⟨fun t => ⟨Raw.map f t.val,Raw.Good.map_valid f t.property⟩,
    fun u t => Subtype.ext (Raw.vert_map f u t.val)⟩
  natural u t := Subtype.ext (Raw.horiz_map f u t.val)

theorem map_id (J : I → Test C) (X : Pre C) : map J (Transform.id X) = Transform.id (free J X) :=
  Transform.ext fun _ _ t => Subtype.ext (Raw.map_id t.val)

theorem map_seq (J : I → Test C) (f : Transform X Y) (g : Transform Y Z) :
    map J (f.thenMap g) = (map J f).thenMap (map J g) :=
  Transform.ext fun _ _ t => Subtype.ext (Raw.map_seq f g t.val)

theorem natural (J : I → Test C) (f : Transform X Y) :
    (unit J X).thenMap (map J f) = f.thenMap (unit J Y) := rfl

theorem preserve (f : Transform X Y) (a : Transform (J i).src (free J X)) :
    (extend a).thenMap (map J f) = extend (a.thenMap (map J f)) :=
  Transform.ext fun _ _ t => Subtype.ext (Raw.plug_map _ _ t)

end
end SmallObject
end WeakUnits.Theta
