module
public import WeakUnits.CartesianExtension
public import WeakUnits.GridHorns

@[expose] public section

/-! # The two simplicial directions of maps from a product with an outer simplex -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

namespace Flow
open Bisimplex (delta)
variable {G H J : SetPre (wreath C)} {X Y Z : Pre delta}

def times (G : SetPre (wreath C)) (m : Nat) : SetPre (wreath C) where
  obj D := G.obj D × Arrow D.len m
  res f t := (G.res f t.1,f.outer.comp t.2)
  ident t := Prod.ext (G.ident t.1) rfl
  comp f g t := Prod.ext (G.comp f g t.1) rfl

def sample (G : SetPre (wreath C)) (f : Arrow k m) : NatMap (times G k) (times G m) where
  app t := (t.1,t.2.comp f)
  natural _ _ := rfl

def base (a : NatMap G H) (m) : NatMap (times G m) (times H m) where
  app t := (a.app t.1,t.2)
  natural f t := Prod.ext (a.natural f t.1) rfl

def along {R : SetPre (wreath C)} (a : NatMap G H) (p : Label (full H) R) : Label (full G) R where
  val u _ := p.val (a.app u) trivial
  natural f s _ := (p.congr _ _ (a.natural f s)).trans (p.natural f _ _)

def obj (G : SetPre (wreath C)) (T : Pre (wreath C)) : Pre delta where
  obj n := space (full (times G n)) T
  act f := ⟨fun p => along (sample G f) p,fun _ _ => rfl⟩
  ident _ := rfl
  comp _ _ _ := rfl

def atBase (a : NatMap G H) (T : Pre (wreath C)) : Transform (obj H T) (obj G T) where
  val n := ⟨fun p => along (base a n) p,fun _ _ => rfl⟩
  natural _ _ := rfl

def constant (G : SetPre (wreath C)) : Pre (wreath C) where
  obj x := Pasting.discrete (G.obj x)
  act f := ⟨fun t => G.res f t,fun _ _ => rfl⟩
  ident t := G.ident t
  comp f g t := G.comp f g t

def constantMap (a : NatMap G H) : Transform (constant G) (constant H) where
  val _ := ⟨fun x => a.app x,fun _ _ => rfl⟩
  natural f x := a.natural f x

def forget (C : Cat) (X : Pre delta) : Pre (wreath C) where
  obj A := X.obj A.len
  act f := X.act f.outer
  ident t := X.ident t
  comp f g t := X.comp f.outer g.outer t

def forgetMap (C : Cat) (i : Transform X Y) : Transform (forget C X) (forget C Y) where
  val A := i.val A.len
  natural f t := i.natural f.outer t

abbrev product (G : SetPre (wreath C)) (X : Pre delta) :=
  Cartesian.prod (constant G) (forget C X)

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
