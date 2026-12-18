module
public import WeakUnits.StaircaseRank

@[expose] public section

/-! # Embedding each padded staircase in a product with an outer simplex -/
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

def board (S : Shape C) (m : Nat) : SetPre (wreath C) where
  obj D := Hom D S × Arrow D.len m
  res f t := (mul f t.1,f.outer.comp t.2)
  ident t := Prod.ext (Theta.left t.1) rfl
  comp _ _ _ := Prod.ext (Theta.assoc _ _ _).symm rfl

namespace Walk
variable (S : Shape C) (P : Walk S.len m)

def slots := (exact_padding S P.x (Survives.onto P.x_survives)).choose

abbrev shape : Shape C := ⟨S.len+m,slots S P⟩

def proj : Hom (shape S P) S :=
  (exact_padding S P.x (Survives.onto P.x_survives)).choose_spec.choose

theorem padded : Padded (proj S P) :=
  (exact_padding S P.x (Survives.onto P.x_survives)).choose_spec.choose_spec.1

theorem horizontal : (proj S P).outer = P.x :=
  (exact_padding S P.x (Survives.onto P.x_survives)).choose_spec.choose_spec.2

def chart : NatMap (yo (C := wreath C) (shape S P)) (board S m) where
  app g := (mul g (proj S P),g.outer.comp P.y)
  natural _ _ := Prod.ext (Theta.assoc _ _ _) rfl

theorem hits (g : Hom A (shape S P)) :
    P.Fits (mul g (proj S P)).outer (g.outer.comp P.y) := by
  change P.Fits (g.outer.comp (proj S P).outer) _
  rw [horizontal]
  exact P.along _

theorem mono {u v : Hom A (shape S P)} (h : (chart S P).app u = (chart S P).app v) :
    u = v := by
  have a : u.outer.comp (proj S P).outer = v.outer.comp (proj S P).outer :=
    congrArg (fun t : (board S m).obj A => t.1.outer) h
  rw [horizontal] at a
  have b : u.outer.comp P.y = v.outer.comp P.y := congrArg Prod.snd h
  apply (padded S P).cancel _ (congrArg Prod.fst h)
  apply Arrow.ext
  intro i hi
  exact (coordinates (P := P) u.outer i hi).symm.trans
    (by rw [a,b]; exact coordinates v.outer i hi)

def index (f : Arrow a d) (t : Arrow a m) : Arrow a (d+m) where
  atV i h := f.atV i h + t.atV i h
  bound _ _ := Nat.add_le_add (f.bound _ _) (t.bound _ _)
  mono _ _ _ _ b := Nat.add_le_add (f.mono _ _ _ _ b) (t.mono _ _ _ _ b)

theorem contains (g : Hom A S) (t : Arrow A.len m) (e : P.Fits g.outer t) :
    ∃ u : Hom A (shape S P), (chart S P).app u = (g,t) := by
  have b : (index g.outer t).comp P.y = t := Arrow.ext e
  have a : (index g.outer t).comp (proj S P).outer = g.outer := by
    rw [horizontal]
    apply Arrow.ext
    intro i h
    have w := coordinates (P := P) (index g.outer t) i h
    rw [b] at w
    exact Nat.add_right_cancel w
  obtain ⟨u,z,r⟩ := (padded S P).cartesian _ g a
  exact ⟨u,Prod.ext r ((congrArg (fun f => Arrow.comp f P.y) z).trans b)⟩

end Walk

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
