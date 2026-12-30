module
public import Geometry.NondegeneratePresentations
public import WeakUnits.CanonicalPresentation
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.IsConnected

@[expose] public section

/-! # Initial split factorizations make the nondegenerate inclusion final -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
variable (k : Dimension.Effective N) (i : Index (W.earlier r))

abbrev Extensions := StructuredArrow i (includeLabel W a)

def canonical : Extensions W a i :=
  StructuredArrow.mk (S := i) (T := includeLabel W a)
    (Y := (⟨(W.reduce i.val).base⟩ : Labelled N r)) ((W.reduce i.val).leg a)

def descend (t : Extensions W a i) : canonical W a i ⟶ t :=
  StructuredArrow.homMk
    (show (canonical W a i).right ⟶ t.right from
      ⟨(W.reduce i.val).descend a k (p := t.right.data) t.hom,
        (W.reduce i.val).active a k t.hom,(W.reduce i.val).label a k t.hom⟩)
    (Subtype.ext ((W.reduce i.val).factors_through a k t.hom))

theorem unique (t : Extensions W a i) (u : canonical W a i ⟶ t) :
    u = descend W a k i t := by
  apply StructuredArrow.hom_ext
  apply Subtype.ext
  apply (W.reduce i.val).cancel
  exact congrArg (fun z : i ⟶ (includeLabel W a).obj t.right => z.val)
    ((StructuredArrow.w u).trans (StructuredArrow.w (descend W a k i t)).symm)

def initial : IsInitial (canonical W a i) :=
  IsInitial.ofUniqueHom (descend W a k i) (unique W a k i)

include k in
theorem final : (includeLabel W a).Final where
  out i := isConnected_of_isInitial _ (initial W a k i)

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
