module
public import WeakUnits.BendContraction
public import WeakUnits.TravelSegal

@[expose] public section

/-! # The identity component test for all diagrams of marked paths -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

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

open Row (replace fibrantModel replace_equiv)
variable {X Y T : Pre (theta (n+1))}

open Outer (one dom)
open Pasting.ComponentsOf (move_image image_iff image_zero inject_iff complete_iff)
variable (k : SegalFibrant (Support.thetaSystem (n+1)) X)

theorem units {m} (t : (ob (model X)).obj m) :
    ((replace (model X)).val (susp (theta n).pt)).app ((one (model X)).app t) =
      (one (expansion X)).app (((replace (model X)).val (pt (theta n))).app t) :=
  (replace (model X)).natural ((theta (n+1)).last _) _

include k in
theorem reflects_sat {z : (arr X).obj 0}
    (h : (one (model X)).saturation.has (((enter X).val (susp (theta n).pt)).app z)) :
    Invertible (ground X) z := by
  have d := Boundary.good (segal k) (outer (theta n))
  have r : (one (expansion X)).saturation.has
      (((includeMap X).val (susp (theta n).pt)).app z) := move_image units h
  exact Outer.DK.reflect_inverse (includeMap X)
    ((Boundary.good k (outer (theta n))).spinal _) (d.spinal _) (test k).2
    (Outer.Invertible.of_saturated (d.spinal _) (d.endpoints _) r)

include k in
theorem enough : Bend.Enough (C := theta n) X := by
  intro m z h u
  let v := (arr (model X)).act u z
  have r : (one (model X)).saturation.has v := (one (model X)).saturation.stable u h
  apply reflects_sat k
  exact (congrArg (one (model X)).saturation.has
    ((initialIso (susp (theta n).pt) X).right v)).mpr r

include k in
theorem first_test : Vertical.Anodyne
    (Pasting.inside (one (expansion X)).range (one (expansion X)).saturation) := by
  let S := Support.thetaSystem n
  have d := Boundary.good (segal k) (outer (theta n))
  intro A B W a
  exact (complete_iff (f := one (expansion X)) (r := dom (expansion X))
    Outer.dom_one (d.tests.source _)).mpr
      ((inject_iff units (replace_equiv _ _) (replace_equiv _ _)).mp
        (Bend.equivalence (B₀ := S) k (enough k))) a

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
