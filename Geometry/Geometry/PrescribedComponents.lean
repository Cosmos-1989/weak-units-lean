module
public import Geometry.ComponentQuotient
public import Geometry.LabelFibreSquare

@[expose] public section

/-! # The strict nerve built from the chosen pullback and its actual lower skeleton -/

namespace WeakUnits.Geometry.Sites.Skeleton.Prescribed
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))

abbrev P := datum (Reduction.top n) a
abbrev apex := (P a).apex
abbrev nerve := classes (apex a)

def comparison : simplicial (assigned a) ≅ apex a :=
  identify (thetaBasis n) (Reduction.inclusion n) a

def onComponents : SetIso (assigned a).pi (nerve a) :=
  (toClasses (simplicial (assigned a))).trans (classesIso (comparison a))

def lower : SetIso N ((nerve a).pull (Reduction.top n).i) :=
  (assignedLower a).trans ((onComponents a).pull (Reduction.top n).i)

theorem local_apex (s : StrictSegal (Support.thetaSystem n) N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) :
    SegalSpace.Local (Support.thetaSystem (n+1)) (apex a) :=
  local_iso (comparison a)
    ((SegalSpace.local_iff _ _).mpr (Basis.assigned_fibrant a s f))

theorem strict (s : StrictSegal (Support.thetaSystem n) N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T) :
    StrictSegal (Support.thetaSystem (n+1)) (nerve a) :=
  fun x => ((assigned_boundary a s f k).strict x).transfer (onComponents a)

theorem objectwise (s : StrictSegal (Support.thetaSystem n) N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T) (x) :
    Small.ZeroType ((apex a).obj x) :=
  zero_iso ((comparison a).app x)
    ((Small.zero_iff _).mpr ((assigned_boundary a s f k).weak x.unop))

def category (s : PresentationByCategory N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T) :
    PresentationByCategory (nerve a) :=
  .recognize _ (strict a s.strict f k)

theorem square (f : SegalFibrant (Support.thetaSystem (n+1)) T) (x) :
    (P a).FibrantSquare x :=
  Label.fibrant_square (thetaBasis n) (P a)
    ((fibrant_iff _).mpr (DiscreteTarget.fibrant N)) ((fibrant_iff _).mpr f.injective) x

end
end WeakUnits.Geometry.Sites.Skeleton.Prescribed
