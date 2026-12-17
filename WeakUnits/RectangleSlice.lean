module
public import WeakUnits.RectangularIndex
public import WeakUnits.SimplicialReplacement

@[expose] public section

/-! # Positive rectangles over a shape and their contravariant diagram of values -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

structure Slice (F : Index V W) (x : C.Obj) where
  src : D.Obj
  arrow : C.hom (F.obj src) x
  pos : W.has arrow

namespace Slice
variable {a b c d : Slice F x}

structure To (a b : Slice F x) where
  leg : D.hom a.src b.src
  mem : V.has leg
  comm : C.mul (F.map leg) b.arrow = a.arrow

theorem To.ext {f g : To a b} (e : f.leg = g.leg) : f = g := by
  cases f
  cases g
  cases e
  rfl

def unit (a : Slice F x) : To a a where
  leg := D.unit _
  mem := V.unit _
  comm := by rw [F.ident,C.left]

def To.mul (f : To a b) (g : To b c) : To a c where
  leg := D.mul f.leg g.leg
  mem := V.comp f.mem g.mem
  comm := by rw [F.comp,C.assoc,g.comm,f.comm]

def cat (F : Index V W) (x : C.Obj) : Ordinary.Category.{0,0} where
  Obj := Slice F x
  Hom := To
  one := unit
  mul := To.mul
  left f := To.ext (D.left f.leg)
  right f := To.ext (D.right f.leg)
  assoc f g h := To.ext (D.assoc f.leg g.leg h.leg)

def diagram (F : Index V W) (x : C.Obj) (P : Space V) : Bar.Diagram (cat F x) where
  obj a := P.obj a.src
  res f := P.act f.leg f.mem
  unit := P.ident
  comp f g := P.comp _ _ f.mem g.mem

def push (f : C.hom x y) (h : W.has f) (a : Slice F x) : Slice F y :=
  ⟨a.src,C.mul a.arrow f,W.comp a.pos h⟩

def post (F : Index V W) (f : C.hom x y) (h : W.has f) :
    Ordinary.Fun (cat F x) (cat F y) where
  obj a := a.push f h
  map g := ⟨g.leg,g.mem,(C.assoc _ _ _).symm.trans (congrArg (fun v => C.mul v f) g.comm)⟩
  one _ := To.ext rfl
  mul _ _ := To.ext rfl

end Slice
end Positive
end WeakUnits.Theta
