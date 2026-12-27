module
public import WeakUnits.EmbeddedFibres
public import WeakUnits.StepComparison

@[expose] public section

/-! # Stages obtained by free adjunction are closed under active extension -/

namespace WeakUnits.Theta
open Site Collapse CutMaps Dimension
noncomputable section
variable {n : Nat} {A B C : SetPre (theta n)} {m : NatMap A B} {k : NatMap B C}

theorem ActiveEmbedding.up (h : ActiveEmbedding m) :
    ActiveEmbedding (m.pull (Reduction.top n).r) where
  inject e := h.inject e
  extend := by
    rintro x y f u b ⟨a,e⟩
    obtain ⟨z,w,_⟩ := NerveStep.Pulls.up h.pulls a f u b e.symm
    exact ⟨z,w.2⟩

variable {I : Type} {L H : SetPre (theta n)} {w : (theta n).Obj}

theorem NerveStep.Detects.embedding {s : NerveStep L H I (topGlobe n).obj}
    (h : s.Detects) : ActiveEmbedding s.inc where
  inject e := s.inc_inj e
  extend _ u b e := (s.old_range b).mp (h.active u ((s.old_range _).mpr e))

namespace StepComparison
variable {s : NerveStep L H I w} {t : I → B.obj w}
    {q : SetIso A L} (u : StepComparison s m t q)

include u in
theorem monic {x} : Function.Injective (@m.app x) := by
  have sq (b : A.obj x) : u.target.to.app (m.app b) = s.inc.app (q.to.app b) :=
    congrArg (fun p : NatMap A H => p.app b) u.square
  intro a b h
  have e := s.inc_inj ((sq a).symm.trans ((congrArg u.target.to.app h).trans (sq b)))
  exact (q.left a).symm.trans ((congrArg q.inv.app e).trans (q.left b))

include u in
theorem embedding (h : ActiveEmbedding s.inc) : ActiveEmbedding m where
  inject e := u.monic e
  extend := by
    intro x y f l b g
    have e := (s.old_range _).mp ((u.old _).mpr g)
    rw [u.target.to.natural] at e
    exact (u.old b).mp ((s.old_range _).mpr (h.extend f l _ e))

end StepComparison

end
end WeakUnits.Theta
