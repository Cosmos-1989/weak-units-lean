module
public import WeakUnits.AugmentedSite

@[expose] public section

/-! # Active and inert maps on a selected positive site -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented
variable {S : Support C} {U : Subsite W}

structure Closed (S : Support C) (U : Subsite W) : Prop where
  embed : ∀ {x y} (f : C.hom x y), S.inert f → W.has f
  cancel : Hereditary W
  image : ∀ {x y} (f : C.hom x y), W.has f → U.mem x → U.mem (S.image f)

abbrev Shape (U : Subsite W) := {x : C.Obj // U.mem x}
abbrev Place (U : Subsite W) := Option (Shape U)
abbrev allowed (U : Subsite W) := cat U.arrows

def active (S : Support C) (U : Subsite W) :
    ∀ {x y : Place U}, Arr U.arrows x y → Prop
  | _, none, _ => True
  | none, some _, _ => False
  | some _, some _, f => S.active f.val

def inert (S : Support C) (U : Subsite W) :
    ∀ {x y : Place U}, Arr U.arrows x y → Prop
  | none, none, _ => True
  | some _, none, _ => False
  | none, some _, _ => False
  | some _, some _, f => S.inert f.val

def globe (S : Support C) (U : Subsite W) : Place U → Prop
  | none => True
  | some x => S.globe x.val

def size (S : Support C) (U : Subsite W) : Place U → Nat
  | none => 0
  | some x => S.size x.val

variable {x y z : Place U} {a : Arr U.arrows x y} {b : Arr U.arrows y z}

theorem active_mul (p : active S U a) (q : active S U b) :
    active S U (mul U.arrows a b) := by
  cases z with
  | none => trivial
  | some =>
    cases y with
    | none => cases b
    | some =>
      cases x with
      | none => cases a
      | some => exact S.active_mul p q

theorem inert_mul (p : inert S U a) (q : inert S U b) :
    inert S U (mul U.arrows a b) := by
  cases x <;> cases y <;> cases z <;>
    first | exact S.inert_mul p q | exact p | exact q | contradiction

theorem cancel (q : inert S U b) (p : inert S U (mul U.arrows a b)) :
    inert S U a := by
  cases x <;> cases y <;> cases z <;>
    first | exact S.inert_cancel q p | exact p | exact q | contradiction

theorem mono (q : inert S U b) {a' : Arr U.arrows x y}
    (p : mul U.arrows a b = mul U.arrows a' b) : a = a' := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | cases (show False from q) | cases (show Empty from a)
          | exact Subtype.ext (S.mono q (congrArg Subtype.val p))

end Augmented
end
end WeakUnits.Theta.Positive
