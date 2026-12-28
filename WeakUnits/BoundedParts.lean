module
public import WeakUnits.SmallToLargeSections

@[expose] public section

/-! # A small family of domains suffices for arbitrary lifting problems -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

/-- A single representable together with a congruence on all its restrictions. -/
structure Code (n : Nat) where
  p : Shape n
  k : Nat
  eqv : ∀ q l, Setoid ((simplex p k).pt q l)
  stable : ∀ {q r l m} (i : Op r q) (s : Delta m l) (x y : (simplex p k).pt q l),
    (eqv q l).r x y → (eqv r m).r ((simplex p k).res i s x) ((simplex p k).res i s y)

def restrict (c : Code n) (i : Op p q) (s : Delta k l) :
    Quotient (c.eqv q l) → Quotient (c.eqv p k) :=
  Quotient.lift (fun x => Quotient.mk _ ((simplex c.p c.k).res i s x))
    fun x y h => Quotient.sound (c.stable i s x y h)

def shape (c : Code n) : Space.{0} n where
  pt p k := Quotient (c.eqv p k)
  res := restrict c
  ident t := Quotient.inductionOn t fun x => congrArg (Quotient.mk _) ((simplex c.p c.k).ident x)
  comp i j s t x := Quotient.inductionOn x fun y =>
    congrArg (Quotient.mk _) ((simplex c.p c.k).comp i j s t y)

def ofPoint (x : B.pt p k) : Code n where
  p := p
  k := k
  eqv := Image.kernel (vertex x)
  stable i s a b h := ((vertex x).nat i s a).trans
    ((congrArg (B.res i s) h).trans ((vertex x).nat i s b).symm)

theorem contains (x : B.pt p k) :
    ∃ (c : Code n) (g : Hom (shape c) B), Mono g ∧ ∃ t, g.app (p := p) (k := k) t = x :=
  ⟨ofPoint x,Image.map (vertex x),Image.mono _,Quotient.mk _ (Op.ident p,Delta.ident k),B.ident _⟩

structure Panel (n : Nat) where
  code : Code n
  part : Part (shape code)

end
end WeakUnits.Rezk.Kan.Basis
