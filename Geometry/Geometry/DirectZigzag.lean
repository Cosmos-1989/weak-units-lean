module
public import Geometry.DirectModelComparison
public import Geometry.SiteComparison

@[expose] public section

/-! # Natural weak equivalence of diagonal restriction and the recursive folding functor -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
open WeakUnits.Geometry.Multi (Diagrams diagrams)
open WeakUnits.Geometry.Multi.Global (unrestricted truncatedGrid indexed indexedMap)
open WeakUnits.Geometry.Multi.Global.Models (structureOn)
open Presented (completeTheta topTheta)
variable {n : ℕ}
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open WeakUnits.Geometry.Multi.Global
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented

theorem reindex_iso (Q : Presented (product n)) :
    Rezk.Kan.RelativeIso (Models.reindex Q) where
  injective := (diagrams n).functor.bijective_obj.1
  surjective := (diagrams n).functor.bijective_obj.2
  faithful {_ _ _ _} e := (diagrams n).functor.map_injective e
  full f := ⟨(diagrams n).functor.preimage f,(diagrams n).functor.map_preimage f⟩
  reflects _ e := e

theorem lift_zigzag (Q : Presented (product n)) {A : Relative.{1,0}}
    {F G : RelFun A (Models.all Q)}
    (w : Zigzag (F.follow (Models.reindex Q)) (G.follow (Models.reindex Q))) :
    Zigzag F G := by
  have e : Zigzag (F.follow ((Models.reindex Q).follow (reindex_iso Q).inverse))
      (G.follow ((Models.reindex Q).follow (reindex_iso Q).inverse)) :=
    w.post (reindex_iso Q).inverse
  rw [(reindex_iso Q).forward_inv] at e
  exact e

def toDirect (n : ℕ) :
    Change (raw n) ((direct n).follow (Models.reindex (truncatedGrid n))) where
  val X := (diagrams n).toEquivalence.symm.unit.app ((pull (rho n).toFun).obj X)
  weak X := by
    let := Recognition.model (truncatedGrid n)
    let a := (diagrams n).toEquivalence.symm.unitIso.app ((pull (rho n).toFun).obj X)
    exact (Recognition.equivalences (truncatedGrid n) a.hom).mp (by infer_instance)
  natural f := (diagrams n).toEquivalence.symm.unit.naturality ((pull (rho n).toFun).map f)

theorem forward_zigzag (n : ℕ) : Zigzag (direct n) (Models.fromThetaModel n) := by
  apply lift_zigzag (truncatedGrid n)
  have e : (Models.fromThetaModel n).follow (Models.reindex (truncatedGrid n)) =
      (((topTheta n).toModels.follow (Sites.fold n)).follow (truncatedGrid n).forget) := by
    change (((topTheta n).toModels.follow (Sites.fold n)).follow
      ((Multi.sites_iso n).inverse.follow (Multi.toSites n))).follow (truncatedGrid n).forget = _
    rw [(Multi.sites_iso n).inv_forward]
    rfl
  rw [e]
  exact .join (.rev (.step (toDirect n))) (replace_then_fold n)

end
end WeakUnits.Geometry.Sites.Rectangular
