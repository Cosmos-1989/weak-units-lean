module
public import Geometry.RelativeYonedaFace
public import Geometry.PushoutPresheaves

@[expose] public section

/-! # Gluing the two faces and the pullback formula for evaluation on the top globe -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

namespace GlobeBoundary
open Theta.UniversalPair Theta.Collapse

abbrev side (n : ℕ) (e : Bool) := transform (face n e).const
abbrev border (n : ℕ) := transform (edge n).const

theorem pushout (n : ℕ) :
    Shapes (border n) (border n) (side n false) (side n true) :=
  shapes (pushout_of_read (attachment n).pushout)

variable (T : Full (theta n))

abbrev ball := T.obj (op (topGlobe n).obj)
abbrev top := ((ran (Reduction.top n).i).obj T).obj (Prescribed.globe n)
abbrev boundary := Mapping (simplicial (rim n).asPre.const) T

def restriction : ball T ⟶ boundary T :=
  (Cylinders.eval (topGlobe n).obj T).inv ≫ pre (border n) T

def project (e : Bool) : top T ⟶ ball T :=
  ((ran (Reduction.top n).i).obj T).map (opHom ((topRim n).face e)) ≫
    (counit (Reduction.top n).i T).app (op (topGlobe n).obj)

abbrev labelIso := atSkeleton (topGlobe (n+1)).obj T

theorem side_formula (e : Bool) :
    (labelIso T).hom ≫ pre (side n e) T ≫ (Cylinders.eval (topGlobe n).obj T).hom =
      project T e :=
  eval_at_face (i := (Reduction.top n).i) (w := (topGlobe n).obj)
    ((topRim n).face e) (counit _ T)

theorem compatible :
    IsPullback (project T false) (project T true) (restriction T) (restriction T) := by
  let ev := Cylinders.eval (topGlobe n).obj T
  refine (mapping_square (pushout n).presheaves T).of_iso (labelIso T).symm ev ev
    (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Iso.eq_inv_comp _).mpr (side_formula T false)
  · exact (Iso.eq_inv_comp _).mpr (side_formula T true)
  · simp only [restriction,Iso.refl_hom,Category.comp_id,Iso.hom_inv_id_assoc,ev]
  simp only [restriction,Iso.refl_hom,Category.comp_id,Iso.hom_inv_id_assoc,ev]

end GlobeBoundary

end
end WeakUnits.Geometry.Sites.Skeleton
