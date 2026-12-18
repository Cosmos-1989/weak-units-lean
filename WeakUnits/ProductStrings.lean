module
public import WeakUnits.HomotopyEnd

@[expose] public section

/-! # Pairing strings and changing the indexing category of a homotopy end -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

namespace Fubini

def product (J K : Category.{0,0}) : Category.{0,0} where
  Obj := J.Obj × K.Obj
  Hom x y := J.Hom x.1 y.1 × K.Hom x.2 y.2
  one x := (J.one x.1,K.one x.2)
  mul f g := (J.mul f.1 g.1,K.mul f.2 g.2)
  left f := Prod.ext (J.left f.1) (K.left f.2)
  right f := Prod.ext (J.right f.1) (K.right f.2)
  assoc f g h := Prod.ext (J.assoc f.1 g.1 h.1) (K.assoc f.2 g.2 h.2)

def pair (p : String J n) (q : String K n) : String (product J K) n where
  obj i h := (p.obj i h,q.obj i h)
  hom i j a b := (p.hom i j a b,q.hom i j a b)
  unit i h := Prod.ext (p.unit i h) (q.unit i h)
  comp i j k a b c := Prod.ext (p.comp i j k a b c) (q.comp i j k a b c)

def left (p : String (product J K) n) : String J n where
  obj i h := (p.obj i h).1
  hom i j a b := (p.hom i j a b).1
  unit i h := congrArg Prod.fst (p.unit i h)
  comp i j k a b c := congrArg Prod.fst (p.comp i j k a b c)

def right (p : String (product J K) n) : String K n where
  obj i h := (p.obj i h).2
  hom i j a b := (p.hom i j a b).2
  unit i h := congrArg Prod.snd (p.unit i h)
  comp i j k a b c := congrArg Prod.snd (p.comp i j k a b c)

def restrict (E : Bifunctor J) (p : Fun K J) : Bifunctor K where
  obj i j := E.obj (p.obj i) (p.obj j)
  res f g := E.res (p.map f) (p.map g)
  unit t := by rw [p.one,p.one]; exact E.unit t
  comp f g h i t := by rw [p.mul,p.mul]; exact E.comp _ _ _ _ t

def project (E : Bifunctor J) (p : Fun K J) : Map E.hoend (restrict E p).hoend where
  app a := ⟨fun s i h => a.val (s.post p) i h,fun u s i h => a.natural u (s.post p) i h⟩
  natural _ _ := rfl

end Fubini
end Bifunctor
end WeakUnits.Bar
