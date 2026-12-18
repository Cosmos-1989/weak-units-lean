module
public import WeakUnits.NativeMorphism
public import WeakUnits.EnrichedFibrancy

@[expose] public section

/-! # Functorial positive nerves for all four-dimensional strict structures -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

def onLast : Map u.three.next (last U) (last V) :=
  constMap u.four _

def onThird : Map u.two.next (third U) (third V) :=
  String.extendMap (p := u.three) (onLast u) (by decide)

def onSecond : Map u.one.next (second U) (second V) :=
  String.extendMap (p := u.two) (onThird u) (by decide)

def onFirst : Map (onObjects u.obj).next (first U) (first V) :=
  String.extendMap (p := u.one) (onSecond u) (by decide)

def onAll : Map (FaceMap.ident initial) (all U) (all V) :=
  String.extendMap (p := onObjects u.obj) (onFirst u) (by decide)

def onNerve : Mor (nerve U) (nerve V) := (onAll u).mor PUnit.unit

theorem onNerve_id (U : Four.{0}) : onNerve (StrictMap.ident U) = (nerve U).id := by
  apply Mor.ext
  intro X n r
  rfl

theorem onNerve_seq : onNerve (u.seq v) = (onNerve u).seq (onNerve v) := by
  apply Mor.ext
  intro X n r
  rfl

end FourNerve
end Native
end
end WeakUnits.Cells
