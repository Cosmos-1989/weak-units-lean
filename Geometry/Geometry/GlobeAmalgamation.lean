module
public import Geometry.FreePastingMap
public import Geometry.CoproductComparison
public import Geometry.InvariantPushouts

@[expose] public section

/-! # The nerve of the lower skeleton amalgamated with the coproduct of globes -/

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

abbrev rim (z : (theta n).Obj) := ((Support.thetaSystem n).proper z).embed
abbrev globes (I : Type) (z : (theta n).Obj) := Repeated.sum I (yo z)
abbrev rimsMap (I : Type) (z : (theta n).Obj) := Repeated.map I (rim z)
abbrev boundaries (v : NatMap (walls I z) A) := Repeated.desc (spanRight v)
abbrev labels (t : I → B.obj z) := Repeated.desc (topCells t)

theorem mono (I : Type) (z : (theta n).Obj) : CategoryTheory.Mono (rimsMap I z) := by
  let e := Repeated.iso I ((Support.thetaSystem n).proper z).asPre
  have r : e.hom ≫ rimsMap I z = spanLeft I z ≫ (Repeated.iso I (yo z)).hom :=
    Repeated.change I (rim z)
  have m : CategoryTheory.Mono (spanLeft I z) := (mono_iff _).mpr rims_mono
  rw [show rimsMap I z = e.inv ≫ (spanLeft I z ≫ (Repeated.iso I (yo z)).hom) by
    rw [← r,Iso.inv_hom_id_assoc]]
  infer_instance

theorem agrees : boundaries (wall h) ≫ old l = rimsMap I z ≫ labels t :=
  (Repeated.compatible (f := rim z) (I := I) (a := spanRight (wall h))
    (b := topCells t) (d := old l) (comm h)).symm

abbrev amalgamation (v : NatMap (walls I z) A) :=
  pushout (boundaries v) (rimsMap I z)

def paste : amalgamation (wall h) ⟶ simplicial B.const :=
  pushout.desc (old l) (labels t) (agrees h)

theorem old_part : pushout.inl _ _ ≫ paste h = old l :=
  pushout.inl_desc _ _ _

theorem new_part : pushout.inr _ _ ≫ paste h = labels t :=
  pushout.inr_desc _ _ _

theorem on_generator (i : I) :
    (Sigma.ι (Repeated.summands I (yo z)) i ≫ pushout.inr _ _) ≫ paste h =
      transform (Site.yoneda B (t i)).const := by
  rw [Category.assoc,new_part]
  exact Sigma.ι_comp_desc (f := Repeated.summands I (yo z))
    (fun j => Repeated.injection j (yo z) ≫ topCells t) i

open PastingStep (Tested)
variable {T : Full (theta n)} {i : simplicial A.const ⟶ T} {j : globes I z ⟶ T}

theorem any_pushout (w : IsPushout (boundaries (wall h)) (rimsMap I z) i j)
    {f : T ⟶ simplicial B.const} (p : i ≫ f = old l) (q : j ≫ f = labels t) :
    Tested f := by
  have r := Repeated.restrict (f := rim z) (I := I) (a := spanRight (wall h)) w.flip
  apply from_square h r _ p
  rw [Category.assoc,q]
  exact Repeated.descent _

theorem tested : Tested (paste h) :=
  any_pushout h (IsPushout.of_hasPushout _ _) (old_part h) (new_part h)

end FreeAttachment
end
end WeakUnits.Geometry.Sites
