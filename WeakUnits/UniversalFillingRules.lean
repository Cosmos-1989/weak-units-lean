module
public import WeakUnits.FreeRelativeRule
public import WeakUnits.GeneratorLiftingTheorem

@[expose] public section

/-! # Uniform natural extension using only the final generator test -/
namespace WeakUnits.Theta.GlobularTest
open Site Collapse Rewriting.Computad Rewriting.FreeTower
noncomputable section
open Rewriting.Unmarked Cellular
variable {P Q : FreeComputad HorizontalScreen.row faces₁ faces₂ faces₃}
    {F : NatMap P.T Q.T} {p : NatMap P.L Q.L} {q : NatMap P.H Q.H}
theorem Compatible.unique {p' : NatMap P.L Q.L} {q' : NatMap P.H Q.H}
    (h : Compatible P Q F p q) (k : Compatible P Q F p' q') :
    p = p' ∧ q = q' := by
  have e : q = q' := NatMap.ext fun t =>
    Q.asTower.active₃.inject ((h.2 t).symm.trans (k.2 t))
  subst q'
  exact ⟨NatMap.ext fun t => Q.asTower.active₂.inject
    ((h.1 t).symm.trans (k.1 t)),rfl⟩

theorem compatible_of_stages {m : Names P.asTower Q.asTower}
    (h : Stages m F p q) : Compatible P Q F p q :=
  ⟨fun t => congrArg (fun r => NatMap.app r t) h.second.1,
    fun t => congrArg (fun r => NatMap.app r t) h.third.1⟩

variable {A B : SetPre (theta 4)} {v : NatMap A B}
    (a : Relative shapes₁ v) (b : Relative shapes₂ v) (c : Relative shapes₃ v)

/-- A single choice of fillers on the three small sets of shapes
acts on all free computads. -/
def rules (P : FreeComputad HorizontalScreen.row faces₁ faces₂ faces₃) : Rules P v :=
  ⟨P.asTower.pathsIso.rule a P.asTower.one,
    P.asTower.planeIso.rule b P.asTower.two,
    P.asTower.spaceIso.rule c P.asTower.three⟩

theorem natural_rules (h : TakesNames P Q F) :
    (rules a b c P).third.Natural (rules a b c Q).third F ∧
      ∃ p q, Compatible P Q F p q ∧ (rules a b c P).first.Natural (rules a b c Q).first p ∧
        (rules a b c P).second.Natural (rules a b c Q).second q ∧
        ∀ p' q', Compatible P Q F p' q' → p' = p ∧ q' = q := by
  obtain ⟨m,e⟩ := keeps_names h
  obtain ⟨p,q,w⟩ := e.stages
  obtain ⟨x,y,z⟩ := w.layers
  have r := compatible_of_stages (P := P) (Q := Q) w
  exact ⟨StepComparison.rule_natural _ _ c z,p,q,r,StepComparison.rule_natural _ _ a x,
    StepComparison.rule_natural _ _ b y,fun _ _ g => g.unique r⟩

end
end WeakUnits.Theta.GlobularTest
