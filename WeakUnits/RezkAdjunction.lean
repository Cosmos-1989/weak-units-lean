module
public import WeakUnits.RezkExponential

@[expose] public section

/-! # The enriched universal property of the bisimplicial mapping object -/

namespace WeakUnits.Rezk
open Tamsamani Coreflection
open Tamsamani.Transfer (cylinder)
universe u v w z r l
variable {X : Space.{u} 1} {Y : Space.{v} 1} {Z : Space.{w} 1}
    {p q : Shape 1} {m n : Nat}

def pairDiagram (X : Space.{u} 1) (Y : Space.{v} 1) : Space.{max u v} 1 where
  pt p k := X.pt p k × Y.pt p k
  res b t x := (X.res b t x.1,Y.res b t x.2)
  ident _ := Prod.ext (X.ident _) (Y.ident _)
  comp a b s t _ := Prod.ext (X.comp a b s t _) (Y.comp a b s t _)

def plug (Y : Space 1) (x : X.pt p m) : Hom (block Y p m) (pairDiagram X Y) where
  app y := (X.res (y.1,()) y.2.1 x,y.2.2)
  nat a b y := Prod.ext (X.comp a (y.1,()) b y.2.1 x).symm rfl

def abstractMap (f : Hom (pairDiagram X Y) Z) : Hom X (functors Y Z) where
  app x := (plug Y x).comp f
  nat a b x := Hom.ext fun t => congrArg f.app (Prod.ext (X.comp (t.1,()) a t.2.1 b x) rfl)

def applyMap (g : Hom X (functors Y Z)) : Hom (pairDiagram X Y) Z where
  app := fun {p m} x => (g.app x.1).app (Delta.ident p.1,Delta.ident m,x.2)
  nat := by
    intro p q k l a b x
    change (g.app (X.res a b x.1)).app _ = _
    rw [g.nat]
    exact (g.app x.1).nat a b (Delta.ident q.1,Delta.ident l,x.2)

theorem applied (f : Hom (pairDiagram X Y) Z) : applyMap (abstractMap f) = f :=
  Hom.ext fun t => congrArg f.app (Prod.ext (X.ident t.1) rfl)

theorem abstracted (g : Hom X (functors Y Z)) : abstractMap (applyMap g) = g := by
  apply Hom.ext
  intro p k x
  apply Hom.ext
  intro q l t
  exact congrArg (fun e => Hom.app e (p := q) (k := l) (Delta.ident q.1,Delta.ident l,t.2.2))
    (g.nat (t.1,()) t.2.1 x)

end WeakUnits.Rezk
