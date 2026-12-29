module
public import Geometry.StrictSectionArrows

@[expose] public section

/-! # The representative functor and its five natural comparisons in simplicial presheaves -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PrescribedFillers.Tower
open Rewriting.Construction
open Rewriting.Construction.Tower (Choices)
open Rewriting.Construction.Tower.Replacement (Index local_test choices)
open Presented (completeTheta topTheta)
variable {A B : Full (theta 4)}
open Ordinary (RelFun Leg)
open Rewriting.Construction.Tower.Replacement (Q)
open Rewriting.Construction.Tower.Replacement
open Cells.Native
abbrev Ambient := Full (theta 4)
abbrev Endo := RelFun (thetaModels 4) (thetaModels 4)
variable {D E : Target ⥤ Ambient} {x y : Target}

def concrete (f : Endo) : Target ⥤ Ambient where
  obj X := (f.obj X).obj
  map a := (f.map a).hom
  map_id X := congrArg (fun a => a.hom) (f.one X)
  map_comp u v := congrArg (fun a => a.hom) (f.mul u v)

abbrev restriction : Target ⥤ Ambient := (spaces 4).ι
abbrev prescribed := Sites.choose.follow (Sites.realize 4)

theorem identify : prescribed = written nativeRealized := by
  have l : Globular.fromTheta.follow (Globular.realization 4) = nativeRealized :=
    congrArg (fun f => sectionFunctor.follow f) FourNerve.realization_eq
  exact congrArg written l

abbrev resolved := evaluate Rewriting.Construction.Tower.Replacement.replacement
abbrev marked := evaluate markedReplacement
abbrev middle := evaluate bridge
abbrev selected := evaluate Rewriting.Construction.Tower.Replacement.realization
abbrev realised := concrete prescribed

theorem resolves : resolved = restriction ⋙ R := rfl

def promote : restriction ⟶ resolved := Functor.whiskerLeft restriction eta
def toMarked : resolved ⟶ marked := comparison (F := Rewriting.Construction.Tower.Replacement.replacement)
    (G := Rewriting.Construction.Tower.Replacement.markedReplacement) third
def fromMiddle : middle ⟶ marked := comparison (F := Rewriting.Construction.Tower.Replacement.bridge)
    (G := Rewriting.Construction.Tower.Replacement.markedReplacement) second
def toSelected : middle ⟶ selected := comparison (F := Rewriting.Construction.Tower.Replacement.bridge)
    (G := Rewriting.Construction.Tower.Replacement.realization) first

def fromNative : concrete (written nativeRealized) ⟶ selected :=
  comparison (F := nativeRealized) (G := Rewriting.Construction.Tower.Replacement.realization) fifth

def along {M N : Endo} (e : M = N) (v : concrete N ⟶ D) : concrete M ⟶ D :=
  eqToHom (congrArg concrete e) ≫ v

theorem along_weak {M N : Endo} (e : M = N) (v : concrete N ⟶ D) (X : Target)
    (h : pointwise _ (v.app X)) : pointwise _ ((along e v).app X) := by
  subst M
  unfold along
  rw [eqToHom_refl,Category.id_comp]
  exact h

def fromRealised : realised ⟶ selected := along identify fromNative

theorem promote_app (X : Target) : promote.app X = eta.app X.obj := rfl

theorem spectrum (f : Endo) (X : Target) : spaces 4 ((concrete f).obj X) :=
  (f.obj X).property

theorem fromRealised_weak (X : Target) : pointwise _ (fromRealised.app X) :=
  along_weak identify fromNative X (compare_weak (F := nativeRealized)
    (G := Rewriting.Construction.Tower.Replacement.realization) fifth X)

end PrescribedFillers.Tower
end
end WeakUnits.Geometry.Sites
