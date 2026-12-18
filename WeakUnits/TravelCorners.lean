module
public import WeakUnits.TravelComparison
public import WeakUnits.ShapeVertices

@[expose] public section

/-! # Reading ordered vertices and the zero-time level of the diagonal model -/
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

def single (i : Vtx S.len) : NatMap (represent (pt C)) (vertices S) :=
  ⟨fun _ => i,fun _ _ => rfl⟩

def combine (x : Vtx S.len → ((bundle (pt C) T).obj m).obj n) :
    ((lists S T).obj m).obj n where
  val := {
    val := fun t _ => (x t.1).val.val ((wreath C).last _,t.2) trivial
    natural := fun f t _ =>
      ((x t.1).val.congr (s := ((wreath C).last _,f.outer.comp t.2))
        (t := (mul f ((wreath C).last _),f.outer.comp t.2)) trivial trivial
        (Prod.ext ((wreath C).unique (mul f ((wreath C).last _))).symm
        rfl)).trans ((x t.1).val.natural f ((wreath C).last _,t.2) trivial) }
  property := by
    intro i v u
    let p := (wreath C).last (susp C.pt)
    let e := (wreath C).unit (pt C)
    have h := (x i).val.congr (s := (p,v)) (t := (mul p e,v)) trivial trivial
      (Prod.ext (Theta.right p).symm (rfl : v = v))
    exact (congrArg (fun t => Invertible (ground T) ((arr T).act u t)) h).mpr
      ((x i).property e v u)

def coordinate (S : Shape C) (T : Pre (wreath C)) :
    SimpIso (diag (lists S T)) (corners (model T) S) where
  to := ⟨fun x i => (diagMap (pull (single (S := S) i) T)).app x,fun _ _ => rfl⟩
  inv := ⟨fun x => combine x,fun _ _ => rfl⟩
  left _ := rfl
  right x := funext fun i => Subtype.ext (Label.ext fun t _ =>
    (x i).val.congr (s := ((wreath C).last _,t.2)) (t := t) trivial trivial (Prod.ext ((wreath C).unique t.1).symm rfl))

theorem read_tips (x : ((model T).obj S).obj n) :
    (tips (model T) S).app x = (coordinate S T).to.app ((project S T).app x) :=
  funext fun i => Subtype.ext (Label.ext fun t _ => x.val.congr
    (s := (mul t.1 (vertex S i.val (Nat.le_of_lt_succ i.isLt)),t.2))
    (t := (Strings.atVertex _ i.val (Nat.le_of_lt_succ i.isLt),t.2)) trivial trivial
    (Prod.ext (congrArg (fun g => mul g (vertex S i.val (Nat.le_of_lt_succ i.isLt)))
      ((wreath C).unique t.1)) rfl))

def initialIso (S : Shape C) (T : Pre (wreath C)) :
    SimpIso (T.obj S) ((bundle S T).obj 0) where
  to := ⟨fun x => ⟨_,steady_ok x 0⟩,fun u t => Subtype.ext (Label.ext fun g _ =>
    (T.act g.1).natural u t)⟩
  inv := ⟨fun x => x.val.val ((wreath C).unit S,Arrow.drop _) trivial,fun _ _ => rfl⟩
  left x := T.ident x
  right x := Subtype.ext (Label.ext fun t _ =>
    (x.val.natural t.1 ((wreath C).unit S,Arrow.drop _) trivial).symm.trans
      (x.val.congr _ _ (Prod.ext (Theta.right t.1) (Arrow.ext fun i h => (Nat.eq_zero_of_le_zero (t.2.bound i h)).symm))))

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
