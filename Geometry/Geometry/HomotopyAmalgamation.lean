module
public import Geometry.GlobeAmalgamation

@[expose] public section

/-! # Mapping tests and homotopy invariance of the globe attachment -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Theta.Positive

open Theta.NerveStep
namespace FreeAttachment
variable {n : ℕ} {I : Type} {A B : SetPre (theta n)} {z y : (theta n).Obj}
variable {l : NatMap A B} {t : I → B.obj z}
    (h : GlobularTest.Pastes (Support.thetaSystem n) z l t)

abbrev left (v : NatMap (walls I z) A) := pushout.inl (boundaries v) (rimsMap I z)
abbrev right (v : NatMap (walls I z) A) := pushout.inr (boundaries v) (rimsMap I z)

theorem isPushout (v : NatMap (walls I z) A) :
    IsPushout (boundaries v) (rimsMap I z) (left v) (right v) :=
  IsPushout.of_hasPushout _ _

variable (v : NatMap (walls I z) A)

theorem homotopy (T : Full (theta n)) (k : Fibrant T) :
    FibrantSquare (pre (right v) T) (pre (left v) T)
      (pre (rimsMap I z) T) (pre (boundaries v) T) :=
  fibrant_square (isPushout v).flip (mono I z) k

theorem spaces : Shapes (boundaries v) (rimsMap I z) (left v) (right v) :=
  shapes (isPushout v)

variable {D E G U : Full (theta n)}
  {p : D ⟶ E} {q : D ⟶ G} {r : E ⟶ U} {s : G ⟶ U}
  {u : D ⟶ Repeated.sum I ((Support.thetaSystem n).proper z).asPre}
  {i : E ⟶ globes I z} {j : G ⟶ simplicial A.const} {f : U ⟶ amalgamation v}

theorem replacement (w : IsPushout p q r s) (a : CategoryTheory.Mono p)
    (b : u ≫ rimsMap I z = p ≫ i) (c : u ≫ boundaries v = q ≫ j)
    (d : i ≫ right v = r ≫ f) (e : j ≫ left v = s ≫ f)
    (hu : pointwise (theta n) u) (hi : pointwise (theta n) i) (hj : pointwise (theta n) j) :
    pointwise (theta n) f :=
  Cobase.objectwise ⟨w,(isPushout v).flip,a,mono I z,b,c,d,e⟩ hu hi hj

theorem replacement_local (P : Presented (theta n))
    (w : IsPushout p q r s) (a : CategoryTheory.Mono p)
    (b : u ≫ rimsMap I z = p ≫ i) (c : u ≫ boundaries v = q ≫ j)
    (d : i ≫ right v = r ≫ f) (e : j ≫ left v = s ≫ f)
    (hu : P.tested u) (hi : P.tested i) (hj : P.tested j) : P.tested f :=
  Cobase.test ⟨w,(isPushout v).flip,a,mono I z,b,c,d,e⟩ P hu hi hj

end FreeAttachment
end
end WeakUnits.Geometry.Sites
