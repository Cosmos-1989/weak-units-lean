module
public import WeakUnits.TamRecLocalization

@[expose] public section

/-! # Internal functors between bisimplicial sets in arbitrary universes -/

namespace WeakUnits.Rezk
open Tamsamani Coreflection
open Tamsamani.Transfer (cylinder)
universe u v w z r l
variable {X : Space.{u} 1} {Y : Space.{v} 1} {Z : Space.{w} 1}
    {p q : Shape 1} {m n : Nat}

/-- The product of a bisimplex with a diagram. The two copies of Δ
are kept separate, so the horizontal variable parametrizes strings. -/
def block (X : Space.{u} 1) (p : Shape 1) (n : Nat) : Space.{u} 1 where
  pt q m := Delta q.1 p.1 × Delta m n × X.pt q m
  res a b x := (a.1.comp x.1,b.comp x.2.1,X.res a b x.2.2)
  ident _ := Prod.ext rfl (Prod.ext rfl (X.ident _))
  comp a b c d _ := Prod.ext rfl (Prod.ext rfl (X.comp a b c d _))

def changeBlock (X : Space 1) (a : Op p q) (b : Delta m n) :
    Hom (block X p m) (block X q n) where
  app x := (x.1.comp a.1,x.2.1.comp b,x.2.2)
  nat _ _ _ := rfl

def actBlock (f : Hom X Y) (p : Shape 1) (m : Nat) :
    Hom (block X p m) (block Y p m) where
  app x := (x.1,x.2.1,f.app x.2.2)
  nat a b x := Prod.ext rfl (Prod.ext rfl (f.nat a b x.2.2))

def functors (X : Space.{u} 1) (Y : Space.{v} 1) : Space.{max u v} 1 where
  pt p n := Hom (block X p n) Y
  res a b e := (changeBlock X a b).comp e
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def pre (f : Hom X Y) (Z : Space 1) : Hom (functors Y Z) (functors X Z) where
  app e := (actBlock f _ _).comp e
  nat _ _ _ := rfl

def post (X : Space 1) (g : Hom Y Z) : Hom (functors X Y) (functors X Z) where
  app e := e.comp g
  nat _ _ _ := rfl

theorem pre_id (X Y : Space 1) : pre (Hom.id X) Y = Hom.id _ := rfl

theorem pre_seq (f : Hom X Y) (g : Hom Y Z) (D : Space 1) :
    pre (f.comp g) D = (pre g D).comp (pre f D) := rfl

theorem interchange (f : Hom X Y) {D : Space 1} (g : Hom Z D) :
    (pre f Z).comp (post X g) = (post Y g).comp (pre f D) := rfl

variable {f g : Hom X Y}

def sweep (h : VerticalHomotopy f g) (p : Shape 1) (t : Delta n 1) :
    Hom (block X p n) (block Y p n) where
  app x := (x.1,x.2.1,h.hom.app (x.2.1.comp t,x.2.2))
  nat a b x := Prod.ext rfl (Prod.ext rfl (h.hom.nat a b (x.2.1.comp t,x.2.2)))

def pre_homotopy (h : VerticalHomotopy f g) (D : Space 1) :
    VerticalHomotopy (pre f D) (pre g D) where
  hom := ⟨fun x => (sweep h _ x.1).comp x.2, fun _ _ _ => rfl⟩
  start e := Hom.ext fun x => congrArg e.app (Prod.ext rfl (Prod.ext rfl (h.start x.2.2)))
  finish e := Hom.ext fun x => congrArg e.app (Prod.ext rfl (Prod.ext rfl (h.finish x.2.2)))

def post_homotopy (h : VerticalHomotopy f g) (D : Space 1) :
    VerticalHomotopy (post D f) (post D g) where
  hom := {
    app x := {
      app y := h.hom.app (y.2.1.comp x.1,x.2.app y)
      nat a b y := (congrArg (fun z => h.hom.app ((b.comp y.2.1).comp x.1,z))
        (x.2.nat a b y)).trans (h.hom.nat a b (y.2.1.comp x.1,x.2.app y)) }
    nat _ _ _ := rfl }
  start e := Hom.ext fun x => h.start (e.app x)
  finish e := Hom.ext fun x => h.finish (e.app x)

end WeakUnits.Rezk
