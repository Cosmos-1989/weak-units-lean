module
public import WeakUnits.RightExtension
public import WeakUnits.FibrantDensity

@[expose] public section

/-! # The canonical comparison to the rectangular right extension is a homotopy equivalence -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

def forgetPoint {J : Ordinary.Category.{0,0}} {G : Bar.Diagram J}
    (A : G.Base (Pasting.discrete Unit)) :
    Pasting.SimpIso A.limit.space G.limit where
  to := A.underlying
  inv := ⟨fun t => ⟨(),t,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

def ground (P : Space W) : Boundary P (Pasting.discrete Unit) :=
  ⟨fun _ => ⟨fun _ => (),fun _ _ => rfl⟩,fun _ _ _ => rfl⟩

theorem forget (d : (ground P).Dense F x) : Pasting.HEquiv ((unit F P).val x) :=
  Pasting.HEquiv.comp (Pasting.Over.Equiv.forget d) (.of_iso (forgetPoint ((ground P).over F x)))

open Rect

theorem density (n : Nat) {X : Pre (theta n)} (h : SegalFibrant (Support.thetaSystem n) X)
    (x : (theta n).Obj) :
    Pasting.HEquiv ((unit (rho n) (restrict (site n) X)).val x) :=
  forget (Boundary.dense n h x)

theorem density_positive (n : Nat) {P : Space (site n)} (h : SpinalOn n (ground P))
    (x : (theta n).Obj) : Pasting.HEquiv ((unit (rho n) P).val x) :=
  forget (on_all n _ h x)

theorem density_pure (n : Nat) {P : Space (site n)} (h : SpinalPure n (ground P))
    (x : (theta n).Obj) (k : Pure n x) : Pasting.HEquiv ((unit (rho n) P).val x) :=
  forget (on_pure n _ h x k)

end Ran
end Positive
end WeakUnits.Theta
