module
public import WeakUnits.LayerwiseResolution
public import WeakUnits.VerticalHornLift

@[expose] public section

/-! # The left Kan extension along the diagonal of the simplex category -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
variable {m n k l r : Nat}

namespace Embedding
variable {K L : Space.{u} 0} {A B : Space.{v} 1}
abbrev horizontalOp (a : Delta k n) : Op (n := 1) (k,()) (n,()) := (a,())

def diagonal (A : Space.{v} 1) : Space.{v} 0 where
  pt _ n := A.pt (n,()) n
  res _ a x := A.res (horizontalOp a) a x
  ident x := A.ident x
  comp _ _ a b x := A.comp (horizontalOp a) (horizontalOp b) a b x

def along {A : Space.{u} 1} (f : Hom A B) : Hom (diagonal A) (diagonal B) :=
  ⟨fun x => f.app x,fun _ a x => f.nat (horizontalOp a) a x⟩

structure Pairing (K : Space.{u} 0) (m n : Nat) where
  len : Nat
  simplex : K.pt () len
  first : Delta m len
  second : Delta n len

inductive Slide (K : Space.{u} 0) (m n : Nat) :
    Pairing K m n → Pairing K m n → Prop where
  | step {k l : Nat} (z : K.pt () l) (s : Delta k l) (a : Delta m k) (b : Delta n k) :
    Slide K m n ⟨k,K.res () s z,a,b⟩ ⟨l,z,a.comp s,b.comp s⟩

abbrev Cell (K : Space.{u} 0) (m n : Nat) := Quot (Slide K m n)

def cell (z : K.pt () l) (a : Delta m l) (b : Delta n l) : Cell K m n :=
  Quot.mk _ ⟨l,z,a,b⟩

theorem slide (z : K.pt () l) (s : Delta k l) (a : Delta m k) (b : Delta n k) :
    cell (K.res () s z) a b = cell z (a.comp s) (b.comp s) :=
  Quot.sound (.step z s a b)

def pull (a : Delta m k) (b : Delta n l) : Cell K k l → Cell K m n :=
  Quot.lift (fun t : Pairing K k l => cell t.simplex (a.comp t.first) (b.comp t.second))
    (by rintro _ _ ⟨z,d,u,v⟩; exact slide z d (a.comp u) (b.comp v))

def spread (K : Space.{u} 0) : Space.{u} 1 where
  pt p k := Cell K p.1 k
  res a b := pull a.1 b
  ident x := Quot.inductionOn x fun _ => rfl
  comp _ _ _ _ x := Quot.inductionOn x fun _ => rfl

def place (f : Hom K (diagonal A)) : Hom (spread K) A where
  app {p k} := Quot.lift
    (fun y : Pairing K p.1 k => A.res (horizontalOp y.first) y.second (f.app y.simplex))
    (by
      rintro _ _ ⟨z,d,a,b⟩
      exact (congrArg (A.res (horizontalOp a) b) (f.nat () d z)).trans
        (A.comp (horizontalOp a) (horizontalOp d) b d _))
  nat a b x := Quot.inductionOn x fun y =>
    (A.comp a (horizontalOp y.first) b y.second (f.app y.simplex)).symm

def unit (K : Space.{u} 0) : Hom K (diagonal (spread K)) where
  app x := cell x (Delta.ident _) (Delta.ident _)
  nat _ s x := slide x s _ _

def sample (f : Hom (spread K) A) : Hom K (diagonal A) := (unit K).comp (along f)

theorem sample_place (f : Hom K (diagonal A)) : sample (place f) = f :=
  Hom.ext fun x => A.ident (f.app x)

theorem place_sample (f : Hom (spread K) A) : place (sample f) = f :=
  Hom.ext fun x => Quot.inductionOn x fun y =>
    (f.nat (horizontalOp y.first) y.second (cell y.simplex (Delta.ident _) (Delta.ident _))).symm

end Embedding
end
end WeakUnits.Rezk.Kan
