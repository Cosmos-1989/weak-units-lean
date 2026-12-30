module
public import Geometry.RelatedBoundaryLabels
public import Geometry.EnrichedBoundaryMaps
public import Geometry.CartesianTower

@[expose] public section

/-! # Homotopic labellings give isomorphic strict four-categories over the prescribed skeleton -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched
open CategoryTheory Limits Opposite
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary
open WeakUnits.Geometry.Unital (StrictCat)
noncomputable section
variable {B : (strict 3).Obj} {T : Pre (theta 4)}
  (a b : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
  (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T)

def realizedIso {n : ℕ} {K L : SetPre (theta n)} (X : Realized K) (Y : Realized L)
    (e : SetIso K L) : (⟨X.obj⟩ : StrictCat n) ≅ ⟨Y.obj⟩ where
  hom := X.map Y e.to
  inv := Y.map X e.inv
  hom_inv_id := (X.map_seq Y X e.to e.inv).trans
    ((congrArg (X.map X) (NatMap.ext fun t => e.left t)).trans X.map_id)
  inv_hom_id := (Y.map_seq X Y e.inv e.to).trans
    ((congrArg (Y.map Y) (NatMap.ext fun t => e.right t)).trans Y.map_id)

abbrev category (a : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
    (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T) : StrictCat 4 :=
  ⟨four a f k⟩

def transport (e : Prescribed.OverLower a b) : category a f k ≅ category b f k :=
  realizedIso (ambient a f k) (ambient b f k) e.iso

def OverSkeleton (e : category a f k ≅ category b f k) : Prop :=
  (skeleton a f k).to.seq (((StrictTower.shapes 4).map e.hom).pull (Reduction.top 3).i) = (skeleton b f k).to

theorem fixes (e : Prescribed.OverLower a b) : OverSkeleton a b f k (transport a b f k e) := by
  apply NatMap.ext
  intro x t
  have w := congrArg (fun p => NatMap.app (x := x) p t) e.fixes
  exact ((ambient a f k).map_at (ambient b f k) e.iso.to ((Prescribed.lower a).to.app t)).trans
    (congrArg (ambient b f k).iso.to.app w)

theorem same_labelling (e : Positive.Related a b) :
    ∃ j : category a f k ≅ category b f k, OverSkeleton a b f k j := by
  obtain ⟨g⟩ := Prescribed.related a b f.injective e
  exact ⟨transport a b f k g,fixes a b f k g⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched
