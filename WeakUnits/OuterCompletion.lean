module
public import WeakUnits.MovingSaturation

@[expose] public section

/-! # Completion of the outer Segal direction without altering homs -/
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

include k
theorem contains (v : (arr (expansion X)).obj 0)
    (h : Invertible (ground (expansion X)) v) :
    (one (expansion X)).saturation.has v := by
  let C := theta n
  obtain ⟨u,e⟩ := (replace_equiv (model X) (susp C.pt)).onto v
  obtain ⟨z,rfl⟩ := onto _ u
  have d := Boundary.good (segal k) (outer C)
  have a : Invertible (ground X) z :=
    Outer.DK.reflect_inverse (includeMap X) ((Boundary.good k (outer C)).spinal _)
      (d.spinal _) (test k).2
      ((Outer.Invertible.components (A := ground (expansion X)) (d.spinal _)
        (d.endpoints C.pt) e).mpr h)
  obtain ⟨t,b⟩ := image_zero.mp (move_image (units (X := X))
    (Bend.marked_at (B₀ := Support.thetaSystem n) k a))
  exact image_zero.mpr ⟨t,b.trans e⟩

theorem outer_complete :
    Outer.Complete (W := site n) (X := expansion X)
      (Boundary.closed (site (n+1)) (expansion X)) :=
  ⟨first_test k,fun v h => contains k v (Outer.DK.change_base (ground (expansion X)) h)⟩

theorem maps_homs (a b : (ob X).obj 0) :
    Realization.Pointwise (n := n) (Outer.DK.onHom (C := theta n) (includeMap X) a b) :=
  (test k).2 a b

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
