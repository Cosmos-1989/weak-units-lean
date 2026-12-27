module
public import WeakUnits.StepComparison
public import WeakUnits.SubstitutionHeight

@[expose] public section

/-! # Restricting a comparison of free extensions to the dimension of its generators -/

namespace WeakUnits.Theta
open Site Collapse GlobularTest
noncomputable section
variable {n : Nat} {I : Type} {K L H T : SetPre (theta n)} {z w : (theta n).Obj}

structure PresentationAt (s : NerveStep L H I w) (T : SetPre (theta n))
    (lower : T.obj w → Prop) (t : I → T.obj w) where
  iso : SetIso T H
  old : ∀ x, s.old.has (iso.to.app x) ↔ lower x
  generator : ∀ i, iso.to.app (t i) = s.generator i

def StepComparison.presentation {s : NerveStep L H I w} {l : NatMap K T} {t : I → T.obj w}
    {q : SetIso K L} (u : StepComparison s l t q) :
    PresentationAt s T (fun x => ∃ b, l.app b = x) t :=
  ⟨u.target,u.old,u.onCell⟩

namespace PresentationAt
variable {s : NerveStep L H I w} {lower : T.obj w → Prop} {t : I → T.obj w}
    (p : PresentationAt s T lower t)

theorem top (i : I) (x : T.obj w) : s.generator i = p.iso.to.app x ↔ t i = x := by
  rw [← p.generator]
  exact ⟨fun u => (p.iso.left _).symm.trans
    ((congrArg p.iso.inv.app u).trans (p.iso.left _)),congrArg p.iso.to.app⟩

theorem domain (g : (Support.thetaSystem n).globe w) (x : T.obj w) :
    s.domain.has (p.iso.to.app x) ↔ lower x ∨ ∃ i, t i = x := by
  rw [s.at_globe_iff g,p.old]
  exact or_congr Iff.rfl (exists_congr fun i => p.top i x)

theorem outside (g : (Support.thetaSystem n).globe w) {x : T.obj w}
    (a : ¬ lower x) (b : ∀ i, t i ≠ x) : ¬ s.domain.has (p.iso.to.app x) := by
  intro h
  exact ((p.domain g x).mp h).elim a fun ⟨i,e⟩ => b i e

variable {U : SetPre (theta (n+1))}
    {B : U.obj ((Reduction.top n).i.obj w) → Prop}
    {u : I → U.obj ((Reduction.top n).i.obj w)}

/-- The counit identifies the old part and each specified generating
cell after restriction, without choosing any labels in the new model. -/
def restrict (a : PresentationAt s.raise U B u) :
    PresentationAt s (U.pull (Reduction.top n).i) B u where
  iso := (a.iso.pull (Reduction.top n).i).trans
    (Reduction.restricted (Reduction.inclusion n) H).symm
  old x := by
    let e := Reduction.restricted (Reduction.inclusion n) H
    rw [← a.old x]
    change s.old.has (e.inv.app (a.iso.to.app x)) ↔ s.old.has (a.iso.to.app x)
    constructor
    · intro k
      have d := s.old.stable ((Reduction.top n).counit w) k
      exact (show e.to.app (e.inv.app (a.iso.to.app x)) = a.iso.to.app x from
        e.right _) ▸ (show s.old.has (e.to.app (e.inv.app (a.iso.to.app x))) from d)
    intro k
    exact s.old.stable (Reduction.inverse (Reduction.inclusion n) w) k
  generator i := by
    let e := Reduction.restricted (Reduction.inclusion n) H
    change e.inv.app (a.iso.to.app (u i)) = s.generator i
    rw [a.generator,NerveStep.raise_generator]
    exact e.left _

end PresentationAt

end
end WeakUnits.Theta
