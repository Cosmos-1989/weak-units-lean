module
public import Geometry.ExactBoundaryTheorem
public import WeakUnits.InternalFixedBoundaries

@[expose] public section

/-! # Realizing the fixed-boundary construction in a strict four-category -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary
noncomputable section
variable {B B' : (strict 3).Obj} {T U : Pre (theta 4)}
  (a : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
  (b : Transform (N (n := 3) B').const (U.pull (Reduction.top 3).i))
  (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T)
  (f' : SegalFibrant (Support.thetaSystem 4) U) (k' : (topRim 3).ZeroFibres U)
open Prescribed (apex piece classify globe)

def ambient : Realized (Prescribed.nerve a) :=
  Globes.Boundary.realize _ (Prescribed.strict a ((density 3).strict B) f k)

abbrev four := (ambient a f k).obj
def skeleton : Low B (four a f k) := (ambient a f k).lower (Prescribed.lower a)

def actual (p : Ends B) : Prescribed.cells a p.pair ≃ Between (skeleton a f k) p where
  toFun := (ambient a f k).fill (Prescribed.lower a) p
  invFun := (ambient a f k).cut (Prescribed.lower a) p
  left_inv := (ambient a f k).cut_fill (Prescribed.lower a) p
  right_inv := (ambient a f k).fill_cut (Prescribed.lower a) p

def fibre (p : Ends B) : π₀ (piece a p.pair) ≃ Between (skeleton a f k) p :=
  (classify a p.pair).trans (actual a f k p)

def projection : apex a ⟶ simplicial (N (n := 4) (four a f k)).const :=
  quotient (apex a) ≫ transform (ambient a f k).iso.to.const

theorem trivial (x) : Small.Trivial ((projection a f k).app x) := by
  let i := (ambient a f k).iso
  let e : Pasting.SimpIso ((Prescribed.nerve a).const.obj x.unop)
      ((N (n := 4) (four a f k)).const.obj x.unop) :=
    ⟨i.to.const.val x.unop,i.inv.const.val x.unop,fun _ => i.left _,fun _ => i.right _⟩
  have h : Pasting.TrivialFibration (extract ((quotient (apex a)).app x)) :=
    fun {_ _ _} u => (Small.trivial_iff _).mp
      (quotient_trivial (Prescribed.objectwise a ((density 3).strict B) f k) x) u
  apply (Small.trivial_iff _).mpr
  intro Z V W u
  exact Pasting.TrivialFibration.seq h e.trivial u

theorem weak : pointwise _ (projection a f k) :=
  fun x => (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv
    (Pasting.HEquiv.of_trivial ((Small.trivial_iff _).mp (trivial a f k x))))

theorem vertex (p : Ends B) (t : (piece a p.pair) _⦋0⦌) :
    (Globes.globular 4 4).read (((projection a f k).app (globe 3)).app (op ⦋0⦌)
      ((Prescribed.injection a p.pair).app (op ⦋0⦌) t)) = (fibre a f k p (π₀.mk t)).val := by
  change (ambient a f k).eval 4 (((quotient (apex a)).app (globe 3)).app (op ⦋0⦌) _) =
    (ambient a f k).eval 4 (classify a p.pair (π₀.mk t)).val
  apply congrArg ((ambient a f k).eval 4)
  erw [quotient_at,Small.projection_vertex]
  exact (Prescribed.classify_mk a p.pair t).symm

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched
