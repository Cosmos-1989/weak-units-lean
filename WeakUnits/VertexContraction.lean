module
public import WeakUnits.AxisCone
public import WeakUnits.NerveContraction

@[expose] public section

/-! # Contraction of every category of consecutive rectangles incident to a vertex -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

namespace Cone
variable (c : Cone V)

def increase : Ordinary.Fun (params V) (params V) where
  obj := c.add.obj
  map f := ⟨_,c.add.keep f.property⟩
  one x := Subtype.ext (c.add.ident x)
  mul f g := Subtype.ext (c.add.comp f.val g.val)

def raise : Bar.Change (Bar.ident (params V)) c.increase :=
  ⟨fun x => ⟨_,c.west_pos x⟩,fun f => Subtype.ext (c.natural f.val)⟩

def connect : Bar.Change (Bar.fix (params V) (K := params V) D.pt) c.increase :=
  ⟨fun x => ⟨_,c.east_pos x⟩,fun f =>
    Subtype.ext ((D.left _).trans (c.same f.val).symm)⟩

def contracts : Bar.Contracts (params V) := .cone c.raise c.connect

def atVertex (F : Index V W) {S : Shape C} (i : Fin (S.len+1)) :
    Bar.Contracts (AtVertex F (S := S) i) :=
  c.contracts.retract (forgetVertex F i) (putVertex F i) (anchor F i)

end Cone

def vertexContraction (n) {S : Shape (theta n)} (i : Fin (S.len+1)) :
    Bar.Contracts (AtVertex (rho n) (S := S) i) := (cone n).atVertex _ i

end
end Rect
end Positive
end WeakUnits.Theta
