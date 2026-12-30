module
public import Geometry.LabelledStrictCoordinates

@[expose] public section

/-! # The strict identification on the three-skeleton is natural -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary Unital
noncomputable section
def boundary (P : Input) : Frame P := (frames P).choose

theorem natural {P Q : Input} {s : Frame P} {t : Frame Q}
    (hs : Standard P s) (ht : Standard Q t) (w : P ⟶ Q) :
    s.to.seq (((StrictTower.shapes 4).map (categories.map w)).pull (Reduction.top 3).i) =
      ((StrictTower.shapes 3).map w.hom.left).seq t.to := by
  cases hs with
  | @mk B T a l h =>
    cases ht with
    | @mk B' U b m k =>
      let g : (strict 3).Hom B B' := w.hom.left
      obtain ⟨v,r⟩ := (transformations T U).surjective w.hom.right
      have e : a.thenMap (v.pull (Reduction.top 3).i) =
          ((StrictTower.shapes 3).map g).const.thenMap b := by
        apply (transformations (N (n := 3) B).const (U.pull (Reduction.top 3).i)).injective
        refine Eq.trans ?_ w.hom.w.symm
        exact congrArg (fun y : simplicial T ⟶ simplicial U =>
          transform a ≫ (restrictAlong (Reduction.top 3).i).map y) r
      have ew : forget.map w = arrowOf a b ((StrictTower.shapes 3).map g).const v e :=
        Comma.hom_ext _ _ rfl r.symm
      have z : categories.map w = change a b l h m k g v e := by
        apply congrArg ((ambient a l h).map (ambient b m k))
        exact congrArg (fun y => classesMap (Label.change y)) ew
      rw [z]
      exact lower_natural a b l h m k g v e

def lower : Input ⥤ Full (theta 3) :=
  (ObjectProperty.ι eligible ⋙ Comma.fst _ _) ⋙ nerve 3

def inclusion : lower ⟶ (categories ⋙ nerve 4) ⋙ restrictAlong (Reduction.top 3).i where
  app P := transform (boundary P).to.const
  naturality P Q w :=
    congrArg (fun z : NatMap (N (n := 3) P.obj.left.val)
      ((N (n := 4) (categories.obj Q).val).pull (Reduction.top 3).i) => transform z.const)
      (natural (frames P).choose_spec (frames Q).choose_spec w).symm

def lowerIso : lower ≅ (categories ⋙ nerve 4) ⋙ restrictAlong (Reduction.top 3).i :=
  NatIso.ofComponents (fun P =>
    ⟨inclusion.app P,transform (boundary P).inv.const,by
      exact congrArg (fun z => transform z.const) (NatMap.ext (fun x => (boundary P).left x) :
        (boundary P).to.seq (boundary P).inv = (SetIso.refl _).to),by
      exact congrArg (fun z => transform z.const) (NatMap.ext (fun x => (boundary P).right x) :
        (boundary P).inv.seq (boundary P).to = (SetIso.refl _).to)⟩)
    (fun {_ _} w => inclusion.naturality w)

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
