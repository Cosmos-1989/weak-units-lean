module
public import WeakUnits.ThetaLineFixed
public import WeakUnits.SegalTransfer

@[expose] public section

/-! # Preserving the Segal condition under objectwise replacement -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (Theta.wreath (theta 0))}

open Theta.Support (thetaSystem)
open Theta.Positive.Outer (one dom arr ob tri dom_one)
open TupleFrame (enlarge leave)
open Pasting.Degeneracy (inject)

open Theta.Positive (site)
open Theta.Positive.Boundary (closed)
open Theta.Positive.Outer (Tri cod legMap Inverse CompleteSegal)
open Theta.Strings (leg)
open Pasting.Arc (Rel)

open Theta.Positive.Unital.Change (corners tips atTips withTips alongTips FixedEquiv)
open Theta.Positive.Realization
open Theta.Positive.Unital.Mosaic.Flow.Travel (fixed_unit)

open Pasting (KanFibration)
open Theta.Positive.Boundary (graph graphMap square Tests tests)
open Theta.Site (object_kan)

abbrev SegalMap (S : Pre (Theta.wreath (theta 0))) (x : Theta.Shape (theta 0)) :=
  ((ends S).spine x).map.thenMap ((ends S).strings x).to

/-- The four checks used for an enriched nerve before injective replacement. -/
structure Prepared (S : Pre (Theta.wreath (theta 0))) : Prop where
  kan : ∀ x, KanObject (S.obj x)
  vertices : ∀ x, KanFibration (tips S x)
  source : KanFibration (dom S)
  segal : ∀ x, HEquiv (SegalMap S x)

theorem Prepared.spinal (h : Prepared S) (d : InjectiveFibrant T)
    (f : Transform S T) (w : ∀ x, HEquiv (f.val x)) (x : Theta.Shape (theta 0)) :
    (ends T).Spinal x := by
  have b : Tests (ends T) (thetaSystem 0).wreathSystem False := Theta.Positive.Boundary.tests d _ _
  have k : HEquiv (graphMap f x).map :=
    (graphMap f x).equiv (h.kan _) (object_kan d _) (fun _ => h.source)
      (fun _ => b.source _) (w _) (fun _ => w _)
  have e := (h.segal x).comp k
  unfold SegalMap at e
  erw [Theta.Positive.Boundary.square f (ends S) (ends T) x] at e
  intro K U V i
  exact (KanFibration.trivial_iff (b.spine_fibration x)).mpr (HEquiv.cancel_left (w x)
    (HEquiv.cancel_right (.of_iso ((ends T).strings x)) e)) i

end Line

end
end WeakUnits.Rezk.Kan.Basis
