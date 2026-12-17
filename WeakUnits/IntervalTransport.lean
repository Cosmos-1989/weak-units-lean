module
public import WeakUnits.IntervalPositions

@[expose] public section

/-! # Covariance of the incident intervals and their inner parameters -/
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

abbrev Step (a b : (Intervals F S).Obj) := (Intervals F S).Hom a b

def direction (g : Step a b) : Arrow a.val.src.1 b.val.src.1 := g.leg.1
def parameter (g : Step a b) : D.hom a.val.src.2 b.val.src.2 := g.leg.2

theorem allowed (g : Step a b) : V.has (parameter g) := g.mem.2

theorem consecutive_leg (g : Step a b) : Inert (direction g) :=
  leg_inert g a.property b.property

theorem along (g : Step a b) : (direction g).comp (outer b) = outer a :=
  congrArg Hom.outer g.comm

theorem next_contains (g : Step a b) (h : contains i a) : contains i b :=
  ⟨atV (direction g) (loc h), (congrArg (fun u => atV u (loc h)) (along g)).trans (lookup h)⟩

theorem next_loc (g : Step a b) (h : contains i a) :
    atV (direction g) (loc h) = loc (next_contains g h) :=
  atV_inj (interval b) ((congrArg (fun u => atV u (loc h)) (along g)).trans
    ((lookup h).trans (lookup _).symm))

theorem split (g : Step a b) (h : crosses j a) :
    ∃ l, Cross (direction g) (col h) l ∧ Cross (outer b) l j :=
  split_cross (f := direction g) (g := outer b)
    ((congrArg (fun u => Cross u (col h) j) (along g)).mpr (hit h))

theorem next_crosses (g : Step a b) (h : crosses j a) : crosses j b :=
  ⟨_,(split g h).choose_spec.2⟩

theorem next_col (g : Step a b) (h : crosses j a) :
    Cross (direction g) (col h) (col (next_crosses g h)) := by
  obtain ⟨l,r,k⟩ := split g h
  obtain rfl := same_slot k (hit (next_crosses g h))
  exact r

def columnArrow (h : crosses j a) : C.hom (F.obj a.val.src.2) (S.slot j) :=
  Hom.inner a.val.arrow (col h) j (hit h)

theorem column_positive (h : crosses j a) : W.has (columnArrow h) :=
  a.val.pos.2 _ _ _

theorem next_column (g : Step a b) (h : crosses j a) :
    C.mul (F.map (parameter g)) (columnArrow (next_crosses g h)) = columnArrow h := by
  have d := next_col g h
  have y := hit (next_crosses g h)
  exact (component ((next F).map g.leg) b.val.arrow _ _ _ d y (compose_cross d y)).symm.trans
    (Support.Wreath.inner_eq g.comm _ _ _ (hit h))

end
end Rect
end Positive
end WeakUnits.Theta
