module
public import WeakUnits.PreparedSpines
public import WeakUnits.PushoutReplacement

@[expose] public section

/-! # Injective replacement of a prepared simplicial space -/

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
open Theta.Positive.Boundary (graph graphMap Tests)
open Theta.Site (object_kan)

open Theta.Site (full Part Label yoneda power sections top exact_mapping)
open Theta.Positive.Boundary (Fills)
open Theta.Positive.Boundary.Core (full_lift covered)
open Theta.SmallObject

theorem Prepared.fills (h : Prepared S) (d : InjectiveFibrant T)
    (f : Transform S T) (w : ∀ x, HEquiv (f.val x)) (x : Theta.Shape (theta 0))
    {U V : Sub K} (i : Below U V) : Fills (ends T) (support.core x) i := by
  change Fills (ends T) ((thetaSystem 0).wreathSystem.core x) i
  erw [← Theta.Strings.cover_core (thetaSystem 0) x]
  refine covered (h.spinal d f w x) fun j => ?_
  have e : Theta.Strings.coreColumns (thetaSystem 0) x j = full _ :=
    Part.ext fun _ => iff_of_true trivial trivial
  rw [e]
  exact full_lift _

theorem Prepared.transfer (h : Prepared S) (d : InjectiveFibrant T)
    (f : Transform S T) (w : ∀ x, HEquiv (f.val x)) : Theta.SegalFibrant support T := by
  refine ⟨d,fun x => (exact_mapping _).mp ⟨top _,?_⟩⟩
  intro K U V i p q e
  let b : PartialMap V (Pasting.discrete Unit) := ⟨fun _ _ => (),fun _ _ _ => rfl⟩
  have u := h.fills d f w x i
  have l : p.post (Theta.Site.test T i) = Theta.Site.sections (Theta.Site.power T U) (support.core x) q.point :=
    e.trans (congrArg (fun y => Label.restr y (top _)) q.full_label.symm)
  obtain ⟨t,r,_,s⟩ := u q.point p b (PartialMap.ext fun _ _ => rfl)
    (fun _ _ => PartialMap.ext fun _ _ => rfl) l
  exact ⟨(Theta.Site.yoneda (Theta.Site.power T V) t).label,s,Label.ext fun k _ =>
    (congrArg ((Theta.Site.power T U).res k) r).trans (q.repr k)⟩

theorem Prepared.segal_model (h : Prepared S) : Theta.SegalFibrant support (Replacement.model S) :=
  h.transfer (Replacement.fibrant S) (Replacement.unit S) (Replacement.on_kan h.kan)

end Line

end
end WeakUnits.Rezk.Kan.Basis
