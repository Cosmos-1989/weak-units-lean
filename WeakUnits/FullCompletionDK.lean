module
public import WeakUnits.LargeTupleCompletion

@[expose] public section

/-! # Completion preserves all mapping spaces of an exhaustion by small full models -/
namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

variable {A D : Space.{0} 1} {T Z : Space.{1} 1}
open TupleFrame (enlarge leave)


open Line (Prepared present tipsIn tipsOut line)
open Theta.Positive.Unital.Change (tips)

namespace Exhausted
variable (h : Exhausted T)
include h

theorem essential : Function.Surjective (pcMap (CSS.unit T) (zero 1)) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ t =>
    obtain ⟨s,e⟩ := Stage.support_family (Family.single (X := CSS.completion T)
      (p := zero 1) (k := 0) t)
    obtain ⟨A,j,d,u⟩ := h s
    have r : (range (Stage.inj (range j))).has (p := zero 1) (k := 0) t := e _ u ()
    obtain ⟨w,rfl⟩ := r
    have k := (Stage.reflects d.mono).prepared_essential d.prepared
    obtain ⟨x,q⟩ := k (cls _ w)
    refine ⟨pcMap j (zero 1) x,?_⟩
    have l := congrArg (pcMap (Stage.inj (range j)) (zero 1)) q
    induction x using Quotient.inductionOn with | _ a => exact l

theorem dk : MG.DK (CSS.unit T) := ⟨h.faithful,h.essential⟩

end Exhausted
end
end WeakUnits.Rezk.Kan.Basis
