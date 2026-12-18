module
public import WeakUnits.CompositeFibres
public import WeakUnits.BinarySpaces

@[expose] public section

/-! # The span of binary composition for a complete family of homs -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

variable (X) (a b c : (ob X).obj 0)
abbrev inputs := (hom X a b).prod (hom X b c)
abbrev fromLeft := Pre.fst (hom X a b) (hom X b c)
abbrev fromRight := Pre.snd (hom X a b) (hom X b c)
abbrev pairs := composites (fromLeft X a b c) (fromRight X a b c)
abbrev project : Transform (pairs X a b c) (inputs X a b c) :=
  base (fromLeft X a b c) (fromRight X a b c)
abbrev multiply : Transform (pairs X a b c) (hom X a c) :=
  output (fromLeft X a b c) (fromRight X a b c)

theorem project_trivial {A : Boundary (restrict W.step X) Z} (d : A.Good S.wreathSystem)
    (x : C.Obj) : TrivialFibration ((project X a b c).val x) :=
  trivial _ _ d x

theorem project_equiv {A : Boundary (restrict W.step X) Z} (d : A.Good S.wreathSystem) :
    Equiv (project X a b c) := base_equiv _ _ d
end Action
end
end Outer

end Positive
end WeakUnits.Theta
