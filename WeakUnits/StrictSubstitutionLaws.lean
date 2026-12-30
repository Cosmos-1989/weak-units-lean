module
public import WeakUnits.StrictSubstitutionFunctor

@[expose] public section

/-! # Full faithfulness and composition of the strict action of substitutions -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
open Rewriting.FreeTower
noncomputable section
variable {P Q R : Internal.Computad} {F : Three.Hom P.T Q.T}
open Rewriting.FreeTower.Substitution
theorem realize_faithful : Function.Injective (realizeMap (P := P) (Q := Q)) := by
  intro s t e
  exact Substitution.faithful ((realizeMap_spec (P := P) (Q := Q) s).symm.trans
    ((congrArg (fun u : Maps P Q => test.map u.val) e).trans
      (realizeMap_spec (P := P) (Q := Q) t)))

theorem realize_full : Function.Surjective (realizeMap (P := P) (Q := Q)) := by
  rintro ⟨F,h⟩
  obtain ⟨m,d⟩ := h.names
  obtain ⟨s,e⟩ := Substitution.of_keeps d
  exact ⟨s,Subtype.ext (first_tests.faithful ((realizeMap_spec (P := P) (Q := Q) s).trans e))⟩

theorem realize_id (P : Internal.Computad) :
    (realizeMap (P := P) (Q := P) (Map₃.ident P.partitions.model)).val = Three.one _ := by
  apply first_tests.faithful
  refine (realizeMap_spec (P := P) (Q := P) _).trans ?_
  exact NatMap.ext fun z => (P.partitions.spaceIso.target.left z).trans (Three.right z).symm

theorem realize_comp (s : Substitutions P Q) (t : Substitutions Q R) :
    (realizeMap (P := P) (Q := R) (s.seq t)).val =
      Three.mul (realizeMap (P := P) (Q := Q) s).val (realizeMap (P := Q) (Q := R) t).val := by
  apply first_tests.faithful
  have h (a : Three.Hom P.T Q.T) (b : Three.Hom Q.T R.T) :
      test.map (Three.mul a b) = (test.map a).seq (test.map b) :=
    NatMap.ext fun z => (Three.assoc z a b).symm
  rw [h,realizeMap_spec,realizeMap_spec,realizeMap_spec]
  apply NatMap.ext
  intro x z
  exact congrArg (t.three.seq R.partitions.spaceIso.target.inv).app
    (Q.partitions.spaceIso.target.right (s.three.app (P.partitions.spaceIso.target.to.app z))).symm

end
end WeakUnits.StrictTower.Globes.Internal.Computad
