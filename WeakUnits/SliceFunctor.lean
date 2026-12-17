module
public import WeakUnits.SliceUnit
public import WeakUnits.VertexIntervals

@[expose] public section

/-! # Functoriality of the indexing categories over the positive site -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Slice
variable {u v : Slice F x} {q r : Slice F x}

theorem equal {t : D.Obj} {p q : C.hom (F.obj t) x} {h : W.has p} {k : W.has q}
    (e : p = q) : (⟨t,p,h⟩ : Slice F x) = ⟨t,q,k⟩ := by subst q; rfl

theorem across {f : To u v} {g : To q r} (s : u = q) (t : v = r)
    (e : HEq f.leg g.leg) : HEq f g := by
  subst q r
  exact heq_of_eq (To.ext (eq_of_heq e))

def domain (F : Index V W) (x : C.Obj) : Ordinary.Fun (cat F x) (Rect.params V) where
  obj a := a.src
  map g := ⟨g.leg,g.mem⟩
  one _ := rfl
  mul _ _ := rfl

theorem post_unit (F : Index V W) (x : C.Obj) :
    post F (C.unit x) (W.unit x) = Bar.ident _ := by
  have h (a : Slice F x) : a.push (C.unit x) (W.unit x) = a := equal (C.right _)
  exact Bar.fun_ext h (fun a b _ => across (h a) (h b) HEq.rfl)

variable {z : C.Obj}

theorem post_mul (F : Index V W) (f : C.hom x y) (g : C.hom y z)
    (k : W.has f) (l : W.has g) :
    Bar.seq (post F f k) (post F g l) = post F (C.mul f g) (W.comp k l) := by
  have h (a : Slice F x) : (a.push f k).push g l = a.push (C.mul f g) (W.comp k l) :=
    equal (C.assoc _ _ _)
  exact Bar.fun_ext h (fun a b _ => across (h a) (h b) HEq.rfl)

end Slice
end Positive
end WeakUnits.Theta
