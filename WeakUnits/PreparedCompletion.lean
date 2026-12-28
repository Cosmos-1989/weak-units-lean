module
public import WeakUnits.PreparedReplacement

@[expose] public section

/-! # The completion unit for a prepared diagram is fully faithful and essentially surjective -/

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

open Theta.Positive.Unital.Mosaic.Flow.Travel (unit_essential)
namespace Prepared

abbrev target (S : Pre (Theta.wreath (theta 0))) :=
  Completion.obj (n := 1) (Replacement.model S)

abbrev into (S : Pre (Theta.wreath (theta 0))) : Transform S (target S) :=
  (Replacement.unit S).thenMap (Completion.unit (n := 1) (Replacement.model S))

theorem replacement_fixed (h : Prepared S) : FixedEquiv (C := theta 0) (Replacement.unit S) :=
  FixedEquiv.of_equiv _ (h.kan _) (object_kan (Replacement.fibrant S) _) h.vertices
    (Theta.Positive.Unital.Change.tips_kan (Replacement.fibrant S) (thetaSystem 0))
    (Replacement.on_kan h.kan)

theorem fixed (h : Prepared (present X)) (z : Tuple X m) :
    Invertible (fibreNat (encode (into (present X))) z) :=
  encoded_fixed (h.replacement_fixed.seq
    (fixed_unit (n := 0) h.segal_model True.intro)) z

theorem essential (h : Prepared (present X)) :
    Function.Surjective (pcMap (encode (into (present X))) (zero 1)) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ t =>
    obtain ⟨x,e⟩ := unit_essential (n := 0) h.segal_model True.intro t
    obtain ⟨a,b⟩ := (Replacement.on_kan h.kan (line 0)).onto x
    let S := target (present X)
    let u := Completion.unit (n := 1) (Replacement.model (present X))
    let q := (up S 0).comp (Rows.level (leave (read S)) 0)
    exact ⟨cls X (p := zero 1) a,
      congrArg (pcMap q ()) ((congrArg (u.val (line 0)).components b).trans e)⟩

theorem universal (X : Space.{0} 1) : Universal (encode (into (present X))) :=
  encode_universal _ fun _ k => TrivialFibration.seq (Completion.universal _ k)
    (Theta.Positive.Entire.Fill.universal (Replacement.tests _) (present X)
      k.fibrant.injective (fun j => nomatch j))

theorem complete (X : Space.{0} 1) : Complete (read (target (present X))) :=
  small_complete (Completion.complete (Replacement.model (present X)))

end Prepared
end Line

end
end WeakUnits.Rezk.Kan.Basis
