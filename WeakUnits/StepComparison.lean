module
public import WeakUnits.RebaseNerveStep
public import WeakUnits.ChangeLabelling

@[expose] public section

/-! # Old cells and generating globes in an arbitrary free extension -/

namespace WeakUnits.Theta
open Site Collapse GlobularTest
noncomputable section
variable {n : Nat} {I : Type} {K L H T : SetPre (theta n)} {z w : (theta n).Obj}

/-- At the attaching globe an old cell or an actual generator accounts for the
entire image of the attachment. -/
theorem NerveStep.at_globe_iff (s : NerveStep L H I w)
    (g : (Support.thetaSystem n).globe w) (x : H.obj w) :
    s.domain.has x ↔ s.old.has x ∨ ∃ i, s.generator i = x := by
  constructor
  · intro h
    by_cases k : s.old.has x
    · exact .inl k
    obtain ⟨i,f,e⟩ := s.attachment.cover x h k
    have a : (Support.thetaSystem n).active f := by
      apply Classical.byContradiction
      intro u
      exact k (e ▸ (s.attachment.boundary i f).mpr (((Support.thetaSystem n).proper_iff f).mpr u))
    have b : f = (theta n).unit w := eq_of_heq ((thetaClosed n).rigid
      (thetaGlobeSplit n f g a) rfl).2
    subst f
    exact .inr ⟨i,e⟩
  rintro (u|⟨i,rfl⟩)
  · exact s.attachment.old _ u
  exact s.attachment.land i ((theta n).unit w)

theorem NerveStep.old_range (s : NerveStep L H I w) {a} (x : H.obj a) :
    s.old.has x ↔ ∃ b, s.inc.app b = x := by
  constructor
  · intro u
    exact ⟨s.start.to.app ⟨x,u⟩,congrArg Subtype.val (s.start.left ⟨x,u⟩)⟩
  rintro ⟨b,rfl⟩
  exact (s.start.inv.app b).property

/-- The natural isomorphism provided by freeness, over the previous stage
and with prescribed images for all new generators. -/
structure StepComparison (s : NerveStep L H I w) (l : NatMap K T) (t : I → T.obj w)
    (q : SetIso K L) where
  target : SetIso T H
  square : l.seq target.to = q.to.seq s.inc
  onCell : ∀ i, target.to.app (t i) = s.generator i

namespace StepComparison
variable {s : NerveStep L H I w} {l : NatMap K T} {t : I → T.obj w}
    {q : SetIso K L} (u : StepComparison s l t q)

def obtainIso (s : NerveStep L H I w) (d : GlobeFaces (Support.thetaSystem n) z w)
    (q : SetIso K L) {a : I → Bool → K.obj z}
    (k : StrictSegal (Support.thetaSystem n) H)
    (h : ∀ i e, q.to.app (a i e) = s.side d i e) (v : Free d l t a) :
    StepComparison s l t q :=
  let m := s.rebase_comparison d q k h v
  ⟨m.choose,m.choose_spec.1,m.choose_spec.2⟩

theorem old {a} (x : T.obj a) :
    s.old.has (u.target.to.app x) ↔ ∃ b, l.app b = x := by
  rw [s.old_range]
  have sq (b : K.obj a) : u.target.to.app (l.app b) = s.inc.app (q.to.app b) :=
    congrArg (fun p : NatMap K H => p.app b) u.square
  constructor
  · rintro ⟨b,k⟩
    have v := sq (q.inv.app b)
    rw [q.right,k] at v
    exact ⟨_,(u.target.left _).symm.trans ((congrArg u.target.inv.app v).trans (u.target.left _))⟩
  rintro ⟨b,rfl⟩
  exact ⟨_,(sq b).symm⟩

end StepComparison

end
end WeakUnits.Theta
