module
public import WeakUnits.ThetaLineWalking
public import WeakUnits.WalkingKanEdge
public import WeakUnits.MarkedRows

@[expose] public section

/-! # Every invertible arrow is an edge of the Kan core of the horizontal row -/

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

namespace Groupoid
open Theta.Positive.Unital.Mosaic.Flow (obj vertices)
open Theta.Positive.Unital.Mosaic.Flow.Travel (permitted objects_kan)
open Theta.Bisimplex (row)
abbrev point := vertices (line 0)
abbrev group (S : Pre (Theta.wreath (theta 0))) :=
  row (Theta.Positive.Unital.Mosaic.Flow.Travel.core point S) 0

theorem cases_arrow (v : Arrow 1 1) :
    v = Arrow.ident 1 ∨ ∃ i : Fin 2, v = (Arrow.drop 1).comp (Arrow.pick i) := by
  by_cases h : v.first = v.last
  · refine .inr ⟨⟨v.first,Nat.lt_succ_of_le (v.bound _ _)⟩,Arrow.ext fun i hi =>
      Nat.le_antisymm (Nat.le_trans (v.high i hi) (Nat.le_of_eq h.symm)) (v.low i hi)⟩
  left
  apply Arrow.ext
  intro i hi
  have a := v.first_le
  have b := v.last_le
  unfold Arrow.first Arrow.last at h a b
  change v.atV i hi = i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> omega

theorem invariant {x : (arr S).obj 0} (h : InverseEdge S x) (v : Arrow 1 1) :
    InverseEdge S ((S.act (includeArrow (theta 0) v)).app x) := by
  rcases cases_arrow v with rfl|⟨i,rfl⟩
  · exact (congrArg (InverseEdge S) (S.ident x)).mpr h
  have e : (S.act (includeArrow (theta 0) ((Arrow.drop 1).comp (Arrow.pick i)))).app x =
      (one S).app ((S.act (includeArrow (theta 0) (Arrow.pick i))).app x) :=
    (S.comp ((theta 1).last (line 1)) (includeArrow (theta 0) (Arrow.pick i)) x).symm
  exact (congrArg (InverseEdge S) e).mpr (Theta.Positive.Outer.invertible_one _ _)

def trace (x : (arr S).obj 0) : ((obj point S).obj 1).obj 0 where
  val t _ := (S.act (includeArrow (theta 0) t.2)).app x
  natural f t _ := (S.comp f (includeArrow (theta 0) t.2) x).symm

def select {x : (arr S).obj 0} (h : InverseEdge S x) : (group S).obj 1 :=
  ⟨trace (S := S) x,fun _ v u => by
    have e : u = Arrow.ident 0 := Arrow.ext fun i b => (Nat.eq_zero_of_le_zero (u.bound i b)).trans (Nat.eq_zero_of_le_zero b).symm
    subst u
    exact (congrArg (InverseEdge S) ((arr S).ident _)).mpr (invariant h v)⟩

theorem kan (h : Theta.SegalFibrant support S) : KanObject (group S) :=
  objects_kan (B₀ := thetaSystem 0) h (line 0) 0

end Groupoid

end Line

end
end WeakUnits.Rezk.Kan.Basis
