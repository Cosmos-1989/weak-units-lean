module
public import Geometry.TopGlobeCoproduct
public import Geometry.PrescribedLower
public import WeakUnits.TopPairInclusion

@[expose] public section

/-! # Strict top cells are path components of the two-face subcomplex -/

namespace WeakUnits.Geometry.Sites.Skeleton.Prescribed
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))

open Theta.Collapse SSet

variable (p : TopPair N)

abbrev cells := TopPair.Cells (nerve a) (lower a) p

def changeCells : TopPair.Cells (assigned a).pi (assignedLower a) p ≃ cells a p where
  toFun c := ⟨(onComponents a).to.app c.val,fun j =>
    ((onComponents a).to.natural _ _).symm.trans (congrArg (onComponents a).to.app (c.property j))⟩
  invFun c := ⟨(onComponents a).inv.app c.val,fun j =>
    ((onComponents a).inv.natural _ _).symm.trans
      ((congrArg (onComponents a).inv.app (c.property j)).trans
        ((onComponents a).left (x := (Reduction.top n).i.obj (topGlobe n).obj)
          ((assignedLower a).to.app (p.side j))))⟩
  left_inv _ := Subtype.ext ((onComponents a).left _)
  right_inv _ := Subtype.ext ((onComponents a).right _)

def classify : π₀ (piece a p) ≃ cells a p :=
  (Small.components (piece a p)).symm.trans
    ((Equiv.ofBijective (TopPair.realize a p) (TopPair.bijection a p)).trans (changeCells a p))

theorem classify_value (c : π₀ (piece a p)) :
    (classify a p c).val = mapπ₀ (injection a p) c := by
  induction c with
  | mk t =>
    have h := TopPair.class_value a p ((TopPair.stratum a p).cls t)
    exact (congrArg (onComponents a).to.app h).symm

theorem classify_mk (t : (piece a p) _⦋0⦌) :
    (classify a p (π₀.mk t)).val = π₀.mk (X := top a) ((injection a p).app (op ⦋0⦌) t) :=
  classify_value a p _

theorem projection :
    injection a p ≫ (P a).ambient.app (globe n) =
      (Sites.fixed (simplicial T) (topRim n) (TopPair.labelled p a)).ι := by
  have h : (comparison a).hom ≫ (P a).ambient = transform (assignedMap a) :=
    identify_ambient (thetaBasis n) (Reduction.inclusion n) a
  rw [injection,Category.assoc,← NatTrans.comp_app,h]
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

def realizedCells : ZerothHomotopy (Boundary.region a p) ≃ cells a p :=
  (Boundary.classify a p).toEquiv.trans (changeCells a p)

end
end WeakUnits.Geometry.Sites.Skeleton.Prescribed
