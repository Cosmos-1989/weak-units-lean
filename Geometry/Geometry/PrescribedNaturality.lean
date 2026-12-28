module
public import Geometry.PrescribedCells

@[expose] public section

/-! # The two legs and the lower nerve commute with simultaneous changes of labelling and target -/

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

def change (e : a.thenMap (f.pull (Reduction.top n).i) = g.const.thenMap b) :
    apex a ⟶ apex b :=
  Label.change (arrowOf a b g.const f e)

theorem comparison_natural :
    transform (assignedChange g f e) ≫ (comparison b).hom =
      (comparison a).hom ≫ change a b g f e :=
  identify_natural (thetaBasis n) (Reduction.inclusion n) a b g.const f e

theorem ambient_natural :
    change a b g f e ≫ (P b).ambient = (P a).ambient ≫ transform f :=
  Label.change_ambient _

theorem discrete_natural :
    change a b g f e ≫ quotient (apex b) =
      quotient (apex a) ≫ transform (classesMap (change a b g f e)).const :=
  quotient_natural _

theorem components_natural :
    (onComponents a).to.seq (classesMap (change a b g f e)) =
      (assignedChange g f e).pi.seq (onComponents b).to := by
  let i := assignedChange g f e
  have h := congrArg classesMap (comparison_natural a b g f e)
  rw [← classes_comp,← classes_comp] at h
  have r := classes_natural (transform i)
  apply NatMap.ext
  intro x t
  exact (congrArg (fun v => NatMap.app v ((toClasses (simplicial (assigned a))).to.app
    (x := x) t)) h.symm).trans
    (congrArg (classesMap (comparison b).hom).app (congrArg
      (fun v => NatMap.app v (x := x) t) r.symm))

theorem lower_natural :
    (lower a).to.seq ((classesMap (change a b g f e)).pull (Reduction.top n).i) =
      g.seq (lower b).to := by
  apply NatMap.ext
  intro x t
  let y := (Reduction.top n).i.obj x
  have r := congrArg (fun v : NatMap (assigned a).pi (nerve b) =>
    v.app (x := y) ((assignedLower a).to.app (x := x) t)) (components_natural a b g f e)
  have u := congrArg (fun v : NatMap N ((assigned b).pi.pull (Reduction.top n).i) =>
    v.app (x := x) t) (assigned_natural g f e).2.2
  exact r.trans (congrArg ((onComponents b).to.app (x := y)) u)

def pieceMap (e : a.thenMap (f.pull (Reduction.top n).i) = g.const.thenMap b) (p : TopPair N) :
    piece a p ⟶ piece b (p.map g) :=
  Small.rebuild (TopPair.onStratum a b g f e p)

theorem injection_natural (p : TopPair N) :
    injection a p ≫ (change a b g f e).app (globe n) =
      pieceMap a b g f e p ≫ injection b (p.map g) := by
  have l : insert a p ≫ (transform (assignedChange g f e)).app (globe n) =
      pieceMap a b g f e p ≫ insert b (p.map g) :=
    (Small.maps _ _).symm.injective (TopPair.inclusion_natural a b g f e p)
  rw [injection,injection,Category.assoc,← NatTrans.comp_app,← comparison_natural,
    NatTrans.comp_app,← Category.assoc,l,Category.assoc]

end
end WeakUnits.Geometry.Sites.Skeleton.Prescribed
