module
public import WeakUnits.LargeCellSupport

@[expose] public section

/-! # Cartesian powers and parameters in arbitrary dimensions and universes -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}

def prod (A : Space.{u} n) (B : Space.{v} n) : Space.{max u v} n where
  pt p k := A.pt p k × B.pt p k
  res b s x := (A.res b s x.1,B.res b s x.2)
  ident _ := Prod.ext (A.ident _) (B.ident _)
  comp a b s t _ := Prod.ext (A.comp a b s t _) (B.comp a b s t _)

def prodMap (f : Hom A B) (g : Hom C D) : Hom (prod A C) (prod B D) where
  app x := (f.app x.1,g.app x.2)
  nat b s _ := Prod.ext (f.nat b s _) (g.nat b s _)

def simplex (p : Shape n) (k : Nat) : Space.{0} n where
  pt q l := Op q p × Delta l k
  res b s x := (Op.comp b x.1,s.comp x.2)
  ident _ := Prod.ext (Op.id_comp _) rfl
  comp _ _ _ _ _ := Prod.ext (Op.assoc _ _ _).symm rfl

def move (a : Op p q) (s : Delta k l) : Hom (simplex p k) (simplex q l) where
  app x := (Op.comp x.1 a,x.2.comp s)
  nat b _ x := Prod.ext (Op.assoc b x.1 a) rfl

def vertex (x : A.pt p k) : Hom (simplex p k) A where
  app u := A.res u.1 u.2 x
  nat a s u := (A.comp a u.1 s u.2 x).symm

def power (A : Space.{u} n) (B : Space.{v} n) : Space.{max u v} n where
  pt p k := Hom (prod A (simplex p k)) B
  res a s f := (prodMap (Hom.id A) (move a s)).comp f
  ident f := Hom.ext fun _ => congrArg f.app (Prod.ext rfl (Prod.ext (Op.comp_id _) rfl))
  comp _ _ _ _ f := Hom.ext fun _ => congrArg f.app
    (Prod.ext rfl (Prod.ext (Op.assoc _ _ _) rfl))

def pre (f : Hom A B) (C : Space.{w} n) : Hom (power B C) (power A C) where
  app g := (prodMap f (Hom.id _)).comp g
  nat _ _ _ := rfl

def post (A : Space.{u} n) (f : Hom B C) : Hom (power A B) (power A C) where
  app g := g.comp f
  nat _ _ _ := rfl

def curry (f : Hom (prod A B) C) : Hom B (power A C) where
  app x := (prodMap (Hom.id A) (vertex x)).comp f
  nat a s x := Hom.ext fun t => congrArg f.app (Prod.ext rfl (B.comp t.2.1 a t.2.2 s x))

def uncurry (g : Hom B (power A C)) : Hom (prod A B) C where
  app {p k} x := (g.app x.2).app (x.1,Op.ident p,Delta.ident k)
  nat := by
    intro p q k l a s x
    change (g.app (B.res a s x.2)).app (A.res a s x.1,Op.ident p,Delta.ident k) = _
    rw [g.nat]
    refine Eq.trans ?_ ((g.app x.2).nat a s (x.1,Op.ident q,Delta.ident l))
    exact congrArg (g.app x.2).app (Prod.ext rfl (Prod.ext ((Op.id_comp a).trans
      (Op.comp_id a).symm) rfl))

theorem applied (f : Hom (prod A B) C) : uncurry (curry f) = f :=
  Hom.ext fun _ => congrArg f.app (Prod.ext rfl (B.ident _))

theorem abstracted (g : Hom B (power A C)) : curry (uncurry g) = g := by
  apply Hom.ext
  intro p k x
  apply Hom.ext
  intro q l y
  refine (congrArg (fun f => Hom.app f (p := q) (k := l) (y.1,Op.ident q,Delta.ident l))
    (g.nat y.2.1 y.2.2 x)).trans ?_
  exact congrArg (g.app x).app (Prod.ext rfl (Prod.ext (Op.id_comp _) rfl))

end
end WeakUnits.Rezk.Kan
