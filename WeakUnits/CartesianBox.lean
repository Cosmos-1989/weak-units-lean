module
public import WeakUnits.EntireDiagrams
public import WeakUnits.UnionValues
public import WeakUnits.DiagonalKan

@[expose] public section

/-! # Cartesian pushout products for simplicial presheaves -/
namespace WeakUnits.Theta
open Site
open Pasting (Simp Map KanObject KanFibration TrivialFibration Truncated SimpIso HEquiv Homotopic)
variable {C : Cat} {S : Support C} {d : Height S}
    {x y z w : C.Obj} {K L : SetPre C} {X Y : Pre C} {n : Nat}
noncomputable section

namespace Cartesian
open Positive Entire
variable {A B R : Pre C}

def prod (A B : Pre C) : Pre C where
  obj x := times (A.obj x) (B.obj x)
  act f := ⟨fun p => ((A.act f).app p.1,(B.act f).app p.2),fun u p =>
    Prod.ext ((A.act f).natural u p.1) ((B.act f).natural u p.2)⟩
  ident p := Prod.ext (A.ident p.1) (B.ident p.2)
  comp f g p := Prod.ext (A.comp f g p.1) (B.comp f g p.2)

def left (a : Transform A B) (Y : Pre C) : Transform (prod A Y) (prod B Y) where
  val x := ⟨fun p => ((a.val x).app p.1,p.2),fun u p => Prod.ext ((a.val x).natural u p.1) rfl⟩
  natural f p := Prod.ext (a.natural f p.1) rfl

def right (B : Pre C) (i : Transform X Y) : Transform (prod B X) (prod B Y) where
  val x := ⟨fun p => (p.1,(i.val x).app p.2),fun u p => Prod.ext rfl ((i.val x).natural u p.2)⟩
  natural f p := Prod.ext rfl (i.natural f p.2)

def domain (a : Transform A B) (i : Transform X Y) : Subdiagram (whole (prod B Y)) where
  obj x := Pasting.Boxes.union (a.val x).range (i.val x).range
  stable := by
    rintro x y n f _ t (⟨z,e⟩|⟨z,e⟩)
    · exact .inl ⟨(A.act f).app z,(a.natural f z).trans (congrArg (B.act f).app e)⟩
    exact .inr ⟨(X.act f).app z,(i.natural f z).trans (congrArg (Y.act f).app e)⟩

variable {a : Transform A B} {i : Transform X Y}
    {s : Transform (prod A Y) R} {t : Transform (prod B X) R}

def Matches (a : Transform A B) (i : Transform X Y) (s : Transform (prod A Y) R)
    (t : Transform (prod B X) R) :=
  ∀ x, Pasting.Boxes.Pair (a.val x) (i.val x) (s.val x) (t.val x)

def piece (h : SmallObject.Mono a) (k : SmallObject.Mono i) (e : Matches a i s t) (x) :=
  Pasting.Boxes.glue (h x) (k x) (e x)

def glued (h : SmallObject.Mono a) (k : SmallObject.Mono i) (e : Matches a i s t) :
    Transform (diagram (domain a i).diagram) R where
  val x := (piece h k e x).map.asMap
  natural := by
    rintro x y n f ⟨⟨u,v⟩,⟨z,g⟩|⟨z,g⟩⟩
    · change (a.val y).app z = u at g
      subst u
      have b : ((B.act f).app ((a.val y).app z),(Y.act f).app v) =
          ((a.val x).app ((A.act f).app z),(Y.act f).app v) :=
        Prod.ext (a.natural f z).symm rfl
      exact ((piece h k e x).map.val_eq (.inl ⟨(A.act f).app z,a.natural f z⟩)
        (.inl ⟨(A.act f).app z,rfl⟩) b).trans
        (((piece h k e x).west _ _).trans
          ((s.natural f (z,v)).trans (congrArg (R.act f).app ((piece h k e y).west z v).symm)))
    change (i.val y).app z = v at g
    subst v
    have b : ((B.act f).app u,(Y.act f).app ((i.val y).app z)) =
        ((B.act f).app u,(i.val x).app ((X.act f).app z)) :=
      Prod.ext rfl (i.natural f z).symm
    exact ((piece h k e x).map.val_eq (.inr ⟨(X.act f).app z,i.natural f z⟩)
      (.inr ⟨(X.act f).app z,rfl⟩) b).trans
      (((piece h k e x).south _ _).trans
        ((t.natural f (u,z)).trans (congrArg (R.act f).app ((piece h k e y).south u z).symm)))

end Cartesian

end
end WeakUnits.Theta
