module
public import Geometry.SkeletonPushout
public import Geometry.RealizedPushout

@[expose] public section

/-! # The comparison from Mathlib's chosen pushout -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Theta.Positive
namespace PastingStep
variable {n : ℕ} {U V : Full (theta n)}

open Theta.NerveStep
variable {I : Type} {A B : SetPre (theta n)} {z : (theta n).Obj} (s : NerveStep A B I z)

abbrev source := pushout (boundary I z) (attach s)

def comparison : source s ⟶ simplicial B.const :=
  pushout.desc (labels s) (includeOld s) (matchFaces s)

theorem restriction_left : pushout.inl _ _ ≫ comparison s = labels s :=
  pushout.inl_desc _ _ _

theorem restriction_right : pushout.inr _ _ ≫ comparison s = includeOld s :=
  pushout.inr_desc _ _ _

theorem agrees : comparison s = (square s).isoPushout.inv ≫ compare s := by
  apply pushout.hom_ext
  · rw [restriction_left,← Category.assoc,(square s).inl_isoPushout_inv]
  rw [restriction_right,← Category.assoc,(square s).inr_isoPushout_inv,old]

theorem canonical : Tested (comparison s) :=
  arbitrary s (IsPushout.of_hasPushout _ _) (restriction_left s) (restriction_right s)

theorem onGenerators (i : I) :
    (transform (summand i (yo z)).const ≫ pushout.inl _ _) ≫ comparison s =
      transform (s.attachment.atCell i).const := by
  rw [Category.assoc,restriction_left,onCell]

structure Result : Prop where
  inclusion : CategoryTheory.Mono (boundary I z)
  lower_inclusion : CategoryTheory.Mono (lower s)
  subobject : Shapes (boundary I z) (attach s) (cells s) (lower s)
  chosen : Tested (comparison s)
  old_faces : pushout.inr _ _ ≫ comparison s = includeOld s
  generators : ∀ i : I, (transform (summand i (yo z)).const ≫ pushout.inl _ _) ≫ comparison s =
    transform (s.attachment.atCell i).const
  all : ∀ {T : Full (theta n)} {i : disks I z ⟶ T} {j : simplicial A.const ⟶ T}
    (w : IsPushout (boundary I z) (attach s) i j),
    Tested (w.desc (labels s) (includeOld s) (matchFaces s))

theorem result : Result s :=
  ⟨(mono_iff _).mpr rims_mono, (mono_iff _).mpr s.square_mono,shapes (square s),
    canonical s,restriction_right s,onGenerators s,fun w => byDescent s w⟩

open Rewriting

theorem theorem_1_3 {P : Rules} {Z : Three P} (C : Computad Z) :
    Result C.first ∧ Result C.second ∧ Result C.third :=
  ⟨result _,result _,result _⟩

end PastingStep
end
end WeakUnits.Geometry.Sites
