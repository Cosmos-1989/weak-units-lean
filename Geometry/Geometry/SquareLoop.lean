module
public import Geometry.InfinitePeriod
public import WeakUnits.SquareSummand

@[expose] public section

/-! # The eight edges of the proper division nerve have total winding one -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace SquareLoop

open IntegralPath Cells.Plane.SquareExample


def weights : Cost category where
  w := cost
  add := by
    intro x y z f g
    rcases flat f.down g.down with rfl|rfl
    · rw (config := {transparency := .default}) [idle,Int.zero_add]
    rw (config := {transparency := .default}) [idle,Int.add_zero]

def leg (i k : Bool) : Path.Homotopic.Quotient (point (J := category) (L k)) (point (J := category) (R i)) :=
  (arc (fromL i k)).trans (arc (fromR i k)).symm

theorem displacement (i k : Bool) :
    Shift ((leg i k).map weights.detector)
      (if i = false ∧ k = false then 1 else 0) := by
  rw [leg,maps_trans,maps_symm]
  have h := (weights.along (fromL i k)).trans (weights.along (fromR i k)).symm
  change Shift _ ((cost (L k) (T i k) : ℝ) + -(cost (R i) (T i k) : ℝ)) at h
  rw [cost_l,cost_r] at h
  simpa only [Int.cast_ite,Int.cast_zero,Int.cast_one,neg_zero,add_zero] using h

abbrev baseVertex := point (J := category) (L false)

def generator : FundamentalGroup (space (Bar.nerve category)) baseVertex :=
  FundamentalGroup.fromPath
    (((leg false false).trans (leg false true).symm).trans
      ((leg true true).trans (leg true false).symm))

theorem winding : Shift (generator.toPath.map weights.detector) 1 := by
  have h := ((displacement false false).trans (displacement false true).symm).trans
    ((displacement true true).trans (displacement true false).symm)
  change Shift ((((leg false false).trans (leg false true).symm).trans
    ((leg true true).trans (leg true false).symm)).map _) _
  simp only [maps_trans,maps_symm]
  simpa using h

theorem powers : Function.Injective (fun n : ℤ => generator ^ n) :=
  infinite _ _ winding

end SquareLoop

end
end WeakUnits.Geometry
