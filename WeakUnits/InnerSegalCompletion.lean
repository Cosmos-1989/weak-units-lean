module
public import WeakUnits.LowerCompleteness
public import WeakUnits.OuterCompletion

@[expose] public section

/-! # The complete Segal reflector preserves every hom of an inner-complete Segal diagram -/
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

open Outer (CompleteSegal)
open Change (InnerComplete)
open Realization.Completion (complete equivalence map)
variable (c : InnerComplete X)
include k c

theorem completed : CompleteSegal (expansion X) :=
  ⟨segal k,outer_complete k,
    Change.inner_complete k (injective_expansion k) (preserved k) essential c⟩

omit k c in
theorem fixed_of_pointwise {f : Transform X Y}
    (a : InjectiveFibrant X) (b : InjectiveFibrant Y) (e : Realization.Pointwise f) :
    FixedEquiv (C := theta n) f :=
  Change.FixedEquiv.of_equiv f (object_kan a _) (object_kan b _)
    (Change.tips_kan a (Support.thetaSystem n)) (Change.tips_kan b (Support.thetaSystem n)) e

theorem fixed_unit : FixedEquiv (C := theta n) (Realization.Completion.unit X) := by
  have a := completed k c
  have b := fixed_of_pointwise (Realization.Completion.complete X).fibrant.injective
    (Realization.Completion.complete (expansion X)).fibrant.injective
    ((Realization.Completion.detects _).mp (local_equiv k))
  have t := fixed_of_pointwise a.fibrant.injective
    (Realization.Completion.complete (expansion X)).fibrant.injective
    ((equivalence _).pointwise a (complete _))
  have e := (preserved k).seq t
  erw [← Realization.Completion.natural (includeMap X)] at e
  exact fun S z => HEquiv.cancel_right (b S ((atTips (Realization.Completion.unit X) S).app z)) (e S z)

theorem unit_essential : Outer.DK.Essential (C := theta n) (Realization.Completion.unit X) := by
  intro y
  let r := map (includeMap X)
  let p := pt (theta n)
  have a : HEquiv (r.val p) := (Realization.Completion.detects _).mp (local_equiv k) _
  obtain ⟨x,u⟩ := ((equivalence _).pointwise (completed k c) (complete _) p).onto
    ((r.val p).app y)
  obtain ⟨z,w⟩ := essential x
  refine ⟨z,a.one ?_⟩
  have e : (r.val p).app (((Realization.Completion.unit X).val p).app z) =
      ((Realization.Completion.unit (expansion X)).val p).app (((includeMap X).val p).app z) :=
    SmallObject.apply_eq (Realization.Completion.natural _) z
  exact (congrArg (ob (Realization.Completion.obj (expansion X))).cls e).trans
    ((congrArg ((Realization.Completion.unit (expansion X)).val p).components w).trans u)

theorem unit_test : Outer.DK.Test (C := theta n) (Realization.Completion.unit X) :=
  ⟨unit_essential k c,(fixed_unit k c).faithful⟩

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
