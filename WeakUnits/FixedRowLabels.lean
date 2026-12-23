module
public import WeakUnits.FixedSegalRows

@[expose] public section

/-! # Every map out of a block restriction carries canonical vertex labels -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Fixed

open Unital.Ordinal (atVertex)
variable {R Q : Space (lattice C)}

open Unital.Extension (atPoint fromPoint node pointed by_comp)
open Ran.Strict (lift right one restrictTo)
variable {P : Space (Unital.outer C)}

def name (f : Mor (restrictRows P) R) (z : (P.obj (block a t)).obj n) (i : Fin (a+1)) :=
  ((f.val (0,C.pt)).app (m := n) ((node P (block a t) i).app z))

theorem face_name (f : Mor (restrictRows P) R) (z : (P.obj (block a t)).obj n)
    (i : Fin (a+1)) :
    (vread R t i).app ((f.val (a,t)).app z) =
      (constant R t).app (name f z i) := by
  let q : (delta C).hom (0,t) (0,C.pt) := (Arrow.ident 0,C.last t)
  let r : (delta C).hom (0,t) (a,t) := (Arrow.pick i,C.unit t)
  have h : (lattice C).has q := ⟨Increasing.ident _,trivial⟩
  have k : (lattice C).has r := ⟨Increasing.of_hits fun i => Fin.elim0 i,trivial⟩
  let p := atPoint (block a t) i
  have e : mul ((index C).map q) p = (index C).map r :=
    point (s := t) (S := block a t) rfl
  have u := by_comp (P := P) (f := (index C).map q)
    (h := h.1) (l := fromPoint p) (w := k.1) e z
  exact (f.natural r k z).symm.trans
    ((congrArg (f.val (0,t)).app u.symm).trans (f.natural q h _))

def decorate (f : Mor (restrictRows P) R) : Mor (restrictRows P) (obj R) where
  val x :=
    { app z := ⟨(f.val x).app z,name f (a := x.1) (t := x.2) z,funext (face_name f z)⟩
      natural u z := Pasting.Fork.Pair.ext ((f.val x).natural u z) (funext fun i =>
        (((node P (block x.1 x.2) i).thenMap (f.val (0,C.pt))).natural u z)) }
  natural := by
    rintro ⟨a,s⟩ ⟨b,t⟩ m ⟨u,g⟩ p z
    exact Pasting.Fork.Pair.ext (f.natural _ p z) (funext fun i =>
      congrArg (f.val (0,C.pt)).app (pointed (P := P) (uniform u g) p.1 i z))

theorem decorate_forget (f : Mor (restrictRows P) R) :
    (decorate f).seq (forget R) = f := rfl

end Fixed

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
