module
public import Geometry.ProperStringCofibration
public import Geometry.PresentationPartColimit
public import WeakUnits.WeightedLocalPair

@[expose] public section

/-! # The complement with all its collapsed sections and the local trivial cofibration -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse
open FullComparison (asFunctor)
variable {n : ℕ} {N : SetPre (theta n)} {A : Part N}
    (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)

theorem attached (r : N.obj (topGlobe n).obj) :
    IsPushout (transform (W.L r).embed.const)
      (transform (LocalPair.wall (W.earlier r)).const)
      (transform (LocalPair.evaluate (W.earlier r)).const) (transform (W.earlier r).embed.const) :=
  pushout_of_read (W.attach r)

def complement (x : (theta n).Obj) :
    {t : (W.M r).obj x // ¬ (W.L r).has t} ≃ {s : N.obj x // total (X := N) s = r} where
  toFun t := ⟨(LocalPair.label t.val).val,W.new_total ⟨x,LocalPair.label t.val,t.property⟩⟩
  invFun s := by
    have h : W.principal.over r s.val :=
      ⟨fun u => a ((congrArg A.has s.property).mp (A.stable _ u)),s.property⟩
    let t := W.principal.lift s.val h
    have v : ¬ (W.earlier r).has t := (W.principal.fresh _).mpr h
    refine ⟨LocalPair.name t v,?_⟩
    change ¬ (W.earlier r).has (LocalPair.label (LocalPair.name t v))
    rwa [LocalPair.label_name]
  left_inv t := Subtype.ext (LocalPair.name_label t.val t.property)
  right_inv s := by
    have h : W.principal.over r s.val :=
      ⟨fun u => a ((congrArg A.has s.property).mp (A.stable _ u)),s.property⟩
    let t := W.principal.lift s.val h
    have v : ¬ (W.earlier r).has t := (W.principal.fresh _).mpr h
    exact Subtype.ext (congrArg (fun u : (W.expanded r).obj x => u.val)
      (LocalPair.label_name t v))

include a in
theorem trivial (m : Erasure.Suitable A) :
    Mono (transform (W.L r).embed.const) ∧
      SegalSpace.equivalences (Support.thetaSystem n) (transform (W.L r).embed.const) :=
  ⟨(mono_iff _).mpr (LocalPair.mono_rim (W.earlier r)),
    (SegalSpace.read_test _).mpr (fun T k =>
      Pasting.HEquiv.of_trivial ((Theta.Positive.Entire.Segal.on_part _ T).mpr
        (W.local_trivial a m k)))⟩

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
