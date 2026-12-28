module
public import WeakUnits.ThetaLineTuples

@[expose] public section

/-! # Full faithfulness and essential surjectivity of small Segal completion -/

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

theorem encoded_fixed {f : Transform (present X) S} (h : FixedEquiv (C := theta 0) f)
    (z : Tuple X m) : Invertible (fibreNat (encode f) z) :=
  ((tipsIn_eq z).comp (hom_equiv (h (line m) z))).comp
    (unpack_inv S ((atTips f (line m)).app z))

theorem fixed (d : Segal X) (z : Tuple X m) : Invertible (fibreNat (unit X) z) :=
  encoded_fixed (fixed_unit (n := 0) (segal_present d) True.intro) z

open Theta.Positive.Unital.Mosaic.Flow.Travel (unit_essential)

theorem essential (d : Segal X) : Function.Surjective (pcMap (unit X) (zero 1)) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ t =>
    obtain ⟨x,e⟩ := unit_essential (n := 0) (segal_present d) True.intro t
    let S := Completion.obj (n := 1) (present X)
    let q := (up S 0).comp (Rows.level (leave (read S)) 0)
    exact ⟨cls X (p := zero 1) x,congrArg (pcMap q ()) e⟩

end Line

end
end WeakUnits.Rezk.Kan.Basis
