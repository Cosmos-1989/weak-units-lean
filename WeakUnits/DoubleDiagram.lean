module
public import WeakUnits.SequentialLifts
public import WeakUnits.FrameLifting
public import WeakUnits.SkeletonCells

@[expose] public section

/-! # The diagonal and latching diagrams of a bisimplicial presheaf -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

open Pasting.Skeleta (sk boundary attachBoundary)

/-- A simplicial presheaf with a second simplicial direction, called the row. -/
structure Double (C : Cat) where
  row : C.Obj → Nat → Simp
  vert : ∀ {x m n}, Arrow m n → Map (row x n) (row x m)
  hor : ∀ {x y n}, C.hom x y → Map (row y n) (row x n)
  vid : ∀ {x n k} (s : (row x n).obj k), (vert (Arrow.ident n)).app s = s
  hid : ∀ {x n k} (s : (row x n).obj k), (hor (C.unit x)).app s = s
  vcomp : ∀ {x m n k l} (u : Arrow m n) (v : Arrow n k) (s : (row x k).obj l),
    (vert u).app ((vert v).app s) = (vert (u.comp v)).app s
  hcomp : ∀ {x y z n k} (f : C.hom x y) (g : C.hom y z) (s : (row z n).obj k),
    (hor f).app ((hor g).app s) = (hor (C.mul f g)).app s
  commute : ∀ {x y m n k} (f : C.hom x y) (u : Arrow m n) (s : (row y n).obj k),
    (hor f).app ((vert u).app s) = (vert u).app ((hor f).app s)

namespace Double
variable (B : Double C)

def layer (k : Nat) : Pre C where
  obj x := ⟨fun n => (B.row x n).obj k,fun u => (B.vert u).app,B.vid,B.vcomp⟩
  act f := ⟨(B.hor f).app,B.commute f⟩
  ident := B.hid
  comp := B.hcomp

def diagonal : Pre C where
  obj x :=
    { obj n := (B.row x n).obj n
      act u t := (B.vert u).app ((B.row x _).act u t)
      ident t := (B.vid _).trans ((B.row x _).ident t)
      comp := fun u v _ => (congrArg (B.vert u).app ((B.vert v).natural u _).symm).trans
        ((B.vcomp u v _).trans (congrArg (B.vert (u.comp v)).app ((B.row _ _).comp u v _))) }
  act f :=
    { app := (B.hor f).app
      natural := fun u _ => (B.commute f u _).trans
        (congrArg (B.vert u).app ((B.hor f).natural u _)) }
  ident := B.hid
  comp := B.hcomp

theorem low {a : Map K L} {s : K.obj n} (v : (sk K k).has s) :
    (sk L k).has (a.app s) := by
  obtain ⟨l,h,u,t,rfl⟩ := v
  exact ⟨l,h,u,_,(a.natural u t).symm⟩

def latching (k : Nat) : Subdiagram (whole (B.layer k)) where
  obj x := ⟨fun {n} t => (sk (B.row x n) k).has t,
    fun u _ h => low (a := B.vert u) h⟩
  stable f _ _ h := low (a := B.hor f) h

def skeleta (k : Nat) : Subdiagram (whole B.diagonal) where
  obj x := ⟨fun {n} t => (sk (B.row x n) k).has t,
    fun u _ h => low (a := B.vert u) ((sk _ _).stable u h)⟩
  stable f _ _ h := low (a := B.hor f) h

abbrev latch (k : Nat) : Transform (diagram (B.latching k).diagram) (B.layer k) :=
  transform (B.latching k).embed

abbrev part (k : Nat) := diagram (B.skeleta k).diagram

def step (k : Nat) : Transform (B.part k) (B.part (k+1)) where
  val _ := ⟨fun t => ⟨t.val,Pasting.Skeleta.le _ t.property⟩,fun _ _ => rfl⟩
  natural _ _ := rfl

def tower : Exhaustion B.diagonal where
  part i := B.part (i+1)
  step i := B.step (i+1)
  inc i := transform (B.skeleta (i+1)).embed
  comm _ := rfl
  mono _ _ _ _ _ h := Subtype.ext h
  cover {x m} t := ⟨m,⟨t,Pasting.Skeleta.all (X := B.row x m) t⟩,rfl⟩

end Double

end
end Entire
end Positive
end WeakUnits.Theta
