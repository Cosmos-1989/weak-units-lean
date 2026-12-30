module
public import WeakUnits.TransportCellularLayers
public import WeakUnits.FreeGlobularTest

@[expose] public section

/-! # The source of an attachment in any chosen free model -/
namespace WeakUnits.Theta.StepComparison
open Site Cellular
noncomputable section
variable {n : Nat} {I : Type} {K L H T : SetPre (theta n)} {w : (theta n).Obj}
    {s : NerveStep L H I w} {l : NatMap K T} {t : I → T.obj w}
    {q : SetIso K L} (u : StepComparison s l t q)
def source : Part T := inversePart u.target s.domain

theorem generator_image {a} (i : I) (f : (theta n).hom a w) :
    u.target.to.app (T.res f (t i)) = (s.attachment.atCell i).app f :=
  (u.target.to.natural _ _).trans ((congrArg (H.res f) (u.onCell i)).trans
    ((s.attachment.atCell i).yoneda f))

/-- The part supporting the prescribed labelling is exactly the
union of the old nerve and the images of the generating globes. -/
theorem source_iff {a} (x : T.obj a) :
    u.source.has x ↔ (∃ v, l.app v = x) ∨
      (∃ i, ∃ f : (theta n).hom a w, T.res f (t i) = x) := by
  rw [← u.old]
  constructor
  · intro h
    by_cases e : s.old.has (u.target.to.app x)
    · exact .inl e
    obtain ⟨i,f,r⟩ := s.attachment.cover _ h e
    exact .inr ⟨i,f,(u.target.left _).symm.trans
      ((congrArg u.target.inv.app ((u.generator_image i f).trans r)).trans (u.target.left _))⟩
  rintro (h|⟨i,f,rfl⟩)
  · exact s.attachment.old _ h
  change s.domain.has (u.target.to.app _)
  rw [u.generator_image]
  exact s.attachment.land i f

end
end WeakUnits.Theta.StepComparison
