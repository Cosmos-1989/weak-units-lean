module
public import Geometry.ExactGlobeProjection

@[expose] public section

/-! # Naturality on the full site and equality on each lower section -/

namespace WeakUnits.Geometry.Sites.Skeleton.Exact
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))
open Prescribed (apex piece classify onComponents globe)

variable (g : NatMap N M) (v : Transform T U)
    (e : a.thenMap (v.pull (Reduction.top n).i) = g.const.thenMap b)

theorem on_lower (x : (theta n).Obj) (t : N.obj x) :
    lower b x ((map a b g v e).app (Literal.send (lowEq a x).symm t)) = g.app t := by
  have w := congrArg (fun r : NatMap N ((Prescribed.nerve b).pull (Reduction.top n).i) =>
    r.app t) (Prescribed.lower_natural a b g v e)
  exact (Literal.map_at _ _ (lowEq a x) (lowEq b x) _ t).trans
    ((congrArg (Prescribed.lower b).inv.app w).trans ((Prescribed.lower b).left _))

theorem components :
    (classesMap (Prescribed.change a b g v e)).seq (Literal.read (table b)).inv =
      (Literal.read (table a)).inv.seq (map a b g v e) := by
  apply NatMap.ext
  intro x t
  exact congrArg (fun z => (table b x).write
    ((classesMap (Prescribed.change a b g v e)).app z)) ((table a x).restore t).symm

theorem natural :
    Prescribed.change a b g v e ≫ projection b =
      projection a ≫ transform (map a b g v e).const ∧
    Prescribed.change a b g v e ≫ (Prescribed.P b).ambient =
      (Prescribed.P a).ambient ≫ transform v := by
  refine ⟨?_,Prescribed.ambient_natural a b g v e⟩
  unfold projection
  rw [← Category.assoc,Prescribed.discrete_natural,Category.assoc,Category.assoc]
  apply congrArg (fun f => quotient (apex a) ≫ f)
  exact congrArg (fun p => transform p.const) (components a b g v e)

end
end WeakUnits.Geometry.Sites.Skeleton.Exact
