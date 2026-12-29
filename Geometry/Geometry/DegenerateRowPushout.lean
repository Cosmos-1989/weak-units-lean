module
public import Geometry.InvariantPushouts
public import WeakUnits.GlobularFamilyLocalization

@[expose] public section

/-! # Changing the object row as a homotopy pushout in the ordinary simplicial presheaf category -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site
namespace ObjectRows
open Theta.Positive.Rect.Algebra
open Theta.Positive.Rect.Algebra.Normalize
variable {C : Theta.Cat} (M : Bundle C)

theorem square :
    IsPushout (transform (zero M.space)) (transform (collapse M))
      (transform (includeSpace M)) (transform (includeObjects M)) :=
  pushout_of_read (Normalize.pushout M)

theorem inclusion : CategoryTheory.Mono (transform (zero M.space)) :=
  (mono_iff _).mpr (Normalize.mono M.space)

theorem objectwise :
    Shapes (transform (zero M.space)) (transform (collapse M))
      (transform (includeSpace M)) (transform (includeObjects M)) :=
  shapes (square M)

theorem mapping {F : Full (Positive.Rect.delta C)} (h : Fibrant F) :
    FibrantSquare (pre (transform (includeSpace M)) F) (pre (transform (includeObjects M)) F)
      (pre (transform (zero M.space)) F) (pre (transform (collapse M)) F) :=
  fibrant_square (square M) (inclusion M) h

end ObjectRows
end
end WeakUnits.Geometry.Sites
