module
public import WeakUnits.TravelFixed
public import WeakUnits.FaithfulInverses

@[expose] public section

/-! # Diagonals of squares with invertible horizontal and vertical sides -/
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

namespace Bend
open Outer (Tri legMap dom one)
open Pasting.Cylinder (const meet)
variable {T : Pre (wreath C)}

abbrev I (C : Cat) := susp C.pt
def readAt (z : (arr (model T)).obj n) (p : Arrow 1 1) (v : Arrow 1 n) (u : Arrow 0 n) :=
  (arr T).act u (z.val.val (Theta.lift (I C) p,v) trivial)

def across (z : (arr (model T)).obj n) (v u : Arrow 0 n) :=
  (arr T).act u (z.val.val ((wreath C).unit (I C),(Arrow.drop 1).comp v) trivial)

def Sound (z : (arr (model T)).obj n) :=
  ∀ u : Arrow 0 n, Invertible (ground T) (across z u u)

theorem cross_ok (k : SegalFibrant B₀.wreathSystem T)
    {z : (arr (model T)).obj n} (h : Sound z) (v u : Arrow 0 n) :
    Invertible (ground T) (across z v u) := by
  have a := Boundary.good k (outer C)
  have e : (arr T).cls (across z v v) = (arr T).cls (across z v u) := by
    unfold across
    erw [← (arr T).quotient_zero,← (arr T).quotient_zero,(arr T).quotient.natural,
      (arr T).quotient.natural]
    rfl
  exact (Invertible.components (A := ground T) (a.spinal _) (a.endpoints C.pt) e).mp (h v)

theorem side_ok (z : (arr (model T)).obj n) (i : Fin 2) (v : Arrow 1 n) (u : Arrow 0 n) :
    Invertible (ground T) (readAt z (const i 1) v u) := by
  let g := vertex (I C) i.val (Nat.le_of_lt_succ i.isLt)
  have d : Theta.lift (I C) (const i 1) = mul ((wreath C).last (I C)) g := horizontal_ext rfl
  unfold readAt
  rw [d]
  exact z.property g v u

theorem triangle_of (z : (arr (model T)).obj n) (v : Arrow 1 n) (u : Arrow 0 n) :
    Tri T (across z ((Arrow.pick 0).comp v) u) (readAt z (const 1 1) v u)
      (readAt z (Arrow.ident 1) v u) := by
  let a : Arrow 2 1 := Strings.triangle 0 1 1 (by decide) (by decide) (by decide)
  let b : Arrow 2 1 := Strings.triangle 0 0 1 (by decide) (by decide) (by decide)
  let p := z.val.post (T.operator u)
  let t : (board (I C) n).obj (rep C.pt 2) := (Theta.lift _ a,b.comp v)
  refine ⟨p.val t trivial,?_,?_,?_⟩
  · refine (p.natural (leg C.pt .fst) t trivial).symm.trans ?_
    exact p.congr _ trivial (Prod.ext (horizontal_ext (arrow_ext rfl rfl)) (arrow_ext rfl rfl))
  · refine (p.natural (leg C.pt .snd) t trivial).symm.trans ?_
    exact p.congr _ trivial (Prod.ext (horizontal_ext (arrow_ext rfl rfl)) (arrow_ext rfl rfl))
  · refine (p.natural (leg C.pt .out) t trivial).symm.trans ?_
    exact p.congr _ trivial (Prod.ext (horizontal_ext (arrow_ext rfl rfl)) (arrow_ext rfl rfl))

end Bend

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
