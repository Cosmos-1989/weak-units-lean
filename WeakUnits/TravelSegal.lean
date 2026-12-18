module
public import WeakUnits.TravelFixed
public import WeakUnits.FixedSpines
public import WeakUnits.CompleteRows

@[expose] public section

/-! # A functorial Segal replacement with the same hom diagrams and moving vertices -/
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

abbrev expansion (X : Pre (theta (n+1))) : Pre (theta (n+1)) := fibrantModel (model (C := theta n) X)
def includeMap (X : Pre (theta (n+1))) : Transform X (expansion X) :=
  (enter X).thenMap (replace (model X))

variable (k : SegalFibrant (Support.thetaSystem (n+1)) X)
include k

theorem injective_expansion : InjectiveFibrant (expansion X) :=
  Entire.to_full (Ran.replaced (P := Entire.whole (model (C := theta n) X))
    (fun S => kan (B₀ := Support.thetaSystem n) k S))

theorem preserved : FixedEquiv (C := theta n) (includeMap X) := by
  have b : InjectiveFibrant (expansion X) := injective_expansion k
  let L := Support.thetaSystem n
  exact (fixed_equiv (B₀ := L) k).seq (Change.FixedEquiv.of_equiv (replace _)
    (kan (B₀ := L) k _) (object_kan b _) (model_tips (B₀ := L) k)
    (Change.tips_kan b L) (replace_equiv _))

omit k in
theorem essential : Outer.DK.Essential (C := theta n) (includeMap X) := by
  intro y
  obtain ⟨u,h⟩ := (replace_equiv (model X) (pt (theta n))).onto y
  obtain ⟨x,rfl⟩ := onto _ u
  exact ⟨x,h⟩

theorem segal : SegalFibrant (Support.thetaSystem (n+1)) (expansion X) :=
  Change.fixed_spines k (injective_expansion k) (preserved k) essential

theorem test : Outer.DK.Test (C := theta n) (includeMap X) :=
  ⟨essential,(preserved k).faithful⟩

theorem local_equiv : Realization.Local (includeMap X) :=
  Outer.DK.test_local _ k (segal k) (test k)

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
