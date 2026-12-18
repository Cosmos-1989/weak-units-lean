module
public import WeakUnits.TravelCorners
public import WeakUnits.IsomorphicFibres

@[expose] public section

/-! # The diagonal map preserves all fixed-vertex diagram spaces -/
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

open Bisimplex (row rowMap)
variable {U V : Pasting.Sub (simplex m)} {a : NatMap G H}

namespace Travel
open Repetition (ground)
open Outer (Invertible ob arr)
open Pasting.ComponentsOf (Closed detect)
open Pasting (PartialMap)

open Bisimplex (diag diagMap)
open Bisimplex.Constant (initial fixed)
open Transport (side admits)
open Pasting.Fork (Pair)

open Change (corners tips atTips match_tips withTips alongTips FixedEquiv)
open Pasting (SimpIso)
open Pasting.Arc (fibre)

open Pasting.Over (along_iso reflexive)

def zero (S : Shape C) (T : Pre (wreath C)) :
    SimpIso (corners T S) ((lists S T).obj 0) where
  to :=
    { app := fun x => combine (fun i => (initialIso (pt C) T).to.app (x i))
      natural := fun u x => Subtype.ext (Label.ext fun t _ =>
        (T.act ((wreath C).last _)).natural u (x t.1)) }
  inv := ⟨fun x i => x.val.val (x := pt C) (i,Arrow.drop _) trivial,fun _ _ => rfl⟩
  left x := funext fun i =>
    (congrArg (fun g => (T.act g).app (x i)) ((wreath C).unique ((wreath C).unit (pt C))).symm).trans
      (T.ident (x i))
  right x := Subtype.ext (Label.ext fun t _ =>
    (x.val.natural ((wreath C).last _) (t.1,Arrow.drop _) trivial).symm.trans
      (x.val.congr _ _ (Prod.ext rfl (Arrow.ext fun i h =>
        (Nat.eq_zero_of_le_zero (t.2.bound i h)).symm))))

theorem at_zero (x : (T.obj S).obj n) :
    ((restriction S T).val 0).app ((initialIso S T).to.app x) =
      (zero S T).to.app ((tips T S).app x) :=
  Subtype.ext (Label.ext fun _ _ => (T.comp _ _ _).symm)

theorem at_vertex (z : (corners T S).obj 0) :
    (coordinate S T).to.app ((zero S T).to.app z) =
      (atTips (enter T) S).app z :=
  funext fun i => Subtype.ext (Label.ext fun t _ => congrArg (fun g => (T.act g).app (z i))
    ((wreath C).unique t.1).symm)

theorem fixed_equiv (k : SegalFibrant B₀.wreathSystem T) : FixedEquiv (enter T) := by
  intro S z
  let w := (zero S T).to.app z
  have a := along_iso (a := tips T S) (b := (restriction S T).val 0) (initialIso S T)
    (zero S T) at_zero (show (zero S T).to.app z = w from rfl)
  have b := fibre_equiv (S := S) (T := T) k w
  have c := along_iso (a := project S T) (b := tips (model T) S) (reflexive _) (coordinate S T)
    read_tips (at_vertex z)
  exact (a.comp b).comp c

theorem model_tips (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) :
    KanFibration (tips (model T) S) := by
  have e : tips (model T) S = (project S T).thenMap (coordinate S T).to :=
    Pasting.Map.ext read_tips
  rw [e]
  intro K U V i
  exact Bar.Diagram.NatMap.kan_seq (project_kan k S) (TrivialFibration.kan (coordinate S T).trivial) i

theorem onto (S : Shape C) (x : ((model T).obj S).obj 0) :
    ∃ t, ((enter T).val S).app t = x :=
  (initialIso S T).onto 0 x

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
