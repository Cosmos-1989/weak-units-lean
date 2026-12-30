module
public import WeakUnits.CanonicalPresentation
public import WeakUnits.ExcisionPresentations
public import WeakUnits.PastingTheorem
public import WeakUnits.AttachingCodes

@[expose] public section

/-! # The ordinary pair is a trivial cofibration for each nongenerating principal label -/
namespace WeakUnits.Theta.Weights
open Site Collapse Attachment
noncomputable section
variable {n : Nat} {N : SetPre (theta n)} {A : Part N}
  (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
  {x y : (theta n).Obj}

abbrev M (r : N.obj (topGlobe n).obj) := LocalPair.total (W.earlier r)
abbrev L (r : N.obj (topGlobe n).obj) : Part (W.M r) := LocalPair.rim (W.earlier r)

theorem attach (r : N.obj (topGlobe n).obj) :
    SmallObject.Pushout (W.L r).embed.const (LocalPair.wall (W.earlier r)).const
      (LocalPair.evaluate (W.earlier r)).const (W.earlier r).embed.const :=
  LocalPair.pushout (W.earlier r)

include a

theorem local_presentation (models : Erasure.Suitable A) :
    ∃ I : CutMaps.Thin, Nonempty (Presentation (Support.thetaSystem n) (W.L r) I) ∧
      Join.Conical I := by
  let q : Erasure.Key A := ⟨r,a⟩
  let D := Fibre.model W a (models.rigid q) (models.preserves q) (CutMaps.OrderIso.refl _)
  exact ⟨_,⟨(LocalPair.excision (W.earlier r)).presentation
    (D.presentation W a (models.finite q))⟩,models.conical q⟩

theorem exact_pair (models : Erasure.Suitable A) {T : Pre (theta n)}
    (fib : Descent.Injective T) (ret : LiftsRetracts T) (seg : (Support.thetaSystem n).Segal T) :
    Exact T (W.L r) (full (W.M r)) := by
  obtain ⟨I,⟨D⟩,c⟩ := W.local_presentation a models
  exact D.exact (thetaClosed n) c fib (cylinders_of_retracts ret) seg

theorem local_trivial (models : Erasure.Suitable A) {T : Pre (theta n)}
    (k : SegalFibrant (Support.thetaSystem n) T) :
    Pasting.TrivialFibration (restrictMap T (top (W.L r))) :=
  (exact_mapping _).mp (W.exact_pair a models (Descent.of_injective k.injective)
    (Moving.of_injective k.injective) k.locality)

end
end WeakUnits.Theta.Weights
