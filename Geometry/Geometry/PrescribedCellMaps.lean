module
public import Geometry.PrescribedNaturality

@[expose] public section

/-! # Naturality of the classification on individual pairs of parallel cells -/

namespace WeakUnits.Geometry.Sites.Skeleton.Prescribed
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))
variable (g : NatMap N M) (f : Transform T U)
    (e : a.thenMap (f.pull (Reduction.top n).i) = g.const.thenMap b)

open SSet Theta.Collapse

variable (p : TopPair N)

def cellMap (e : a.thenMap (f.pull (Reduction.top n).i) = g.const.thenMap b)
    (p : TopPair N) (c : cells a p) : cells b (p.map g) :=
  ⟨(classesMap (change a b g f e)).app c.val,fun j => by
    let y := (Reduction.top n).i.obj (topGlobe n).obj
    have r := congrArg (fun v : NatMap N ((nerve b).pull (Reduction.top n).i) =>
      v.app (x := (topGlobe n).obj) (p.side j)) (lower_natural a b g f e)
    exact ((classesMap (change a b g f e)).natural _ _).symm.trans
      ((congrArg ((classesMap (change a b g f e)).app (x := y)) (c.property j)).trans r)⟩

theorem classify_natural (c : π₀ (piece a p)) :
    cellMap a b g f e p (classify a p c) =
      classify b (p.map g) (mapπ₀ (pieceMap a b g f e p) c) := by
  apply Subtype.ext
  change mapπ₀ ((change a b g f e).app (globe n)) (classify a p c).val = _
  erw [classify_value,classify_value,← mapπ₀_comp_apply,injection_natural,mapπ₀_comp_apply]

theorem piece_projection :
    pieceMap a b g f e p ≫
      (Sites.fixed (simplicial U) (topRim n) (TopPair.labelled (p.map g) b)).ι =
    (Sites.fixed (simplicial T) (topRim n) (TopPair.labelled p a)).ι ≫
      (transform f).app (globe n) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem split_natural :
    Sigma.ι (piece a) p ≫ (split a).inv ≫ (change a b g f e).app (globe n) ≫ (split b).hom =
      pieceMap a b g f e p ≫ Sigma.ι (piece b) (p.map g) := by
  rw [← split_injection,← split_injection,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc,injection_natural,Category.assoc]

end
end WeakUnits.Geometry.Sites.Skeleton.Prescribed
