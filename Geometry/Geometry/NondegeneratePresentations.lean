module
public import Geometry.ActivePresentations
public import Geometry.PresentationPartColimit
public import WeakUnits.WeightedPresentations

@[expose] public section

/-! # The full inclusion of nondegenerate presentations in all fresh sections -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)

def includeLabel : Labelled N r ⥤ Index (W.earlier r) where
  obj p := ⟨W.presentation a p.data⟩
  map f := ⟨f.val,Subtype.ext f.property.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem full : (includeLabel W a).Full where
  map_surjective {p q} f := by
    have e : N.res f.val q.data.label = p.data.label := congrArg Subtype.val f.property
    exact ⟨⟨f.val,Fibre.active W a (p := p.data) (q := q.data) e,e⟩,rfl⟩

theorem faithful : (includeLabel W a).Faithful where
  map_injective {p q f g} e := by
    apply Subtype.ext
    exact congrArg (fun z : (includeLabel W a).obj p ⟶ (includeLabel W a).obj q => z.val) e

abbrev fullShapes (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :=
  Labelled.shape N r ⋙ CategoryTheory.yoneda

theorem source_eq : includeLabel W a ⋙ source (W.earlier r) = Labelled.shape N r := rfl

theorem proper (i : Labelled N r) :
    cut (W.earlier r) ((includeLabel W a).obj i).val.label =
      (Support.thetaSystem n).proper i.data.shape := W.proper_piece a i.data

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
