module
public import WeakUnits.DensityStep

@[expose] public section

/-! # The zero-dimensional slice and evaluation of its homotopy limit -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

section
variable {B : Space (site 0)} (H : Boundary B Z) (x : (theta 0).Obj)

def star : Slice (rho 0) x := ⟨(),(),trivial⟩

def pointEval : Over.Hom (H.over (rho 0) x).limit (H.level x) where
  map :=
    { app := fun t => t.cone.val (Bar.String.const (J := Slice.cat (rho 0) x) (star x) _) (Arrow.ident _)
      natural := fun u t => ((t.cone.natural u (Bar.String.const (J := Slice.cat (rho 0) x) (star x) _) (Arrow.ident _)).trans
        (B.ident _)).symm }
  base t := (t.constant (Bar.String.const (J := Slice.cat (rho 0) x) (star x) _) (Arrow.ident _)).trans (Z.ident _)

theorem dense_point : H.Dense (rho 0) x := by
  refine ⟨pointEval H x,.of_eq (Over.Hom.ext fun t => ?_),
    .of_eq (Over.Hom.ext fun t => Bar.Diagram.Base.Section.ext ((pointEval H x).base t)
      (Bar.Cone.ext fun p u => ?_))⟩
  · exact (B.ident _).trans ((B.obj x).ident t)
  exact (B.ident _).trans ((t.cone.natural u (Bar.String.const (J := Slice.cat (rho 0) x) (star x) _) (Arrow.ident _)).trans
    (B.ident _))

end

end
end Rect
end Positive
end WeakUnits.Theta
