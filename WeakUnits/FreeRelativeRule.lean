module
public import WeakUnits.FreeTowerLayers
public import WeakUnits.SegalRelativeFillers
public import WeakUnits.SimultaneousFillingTest

@[expose] public section

/-! # Extension along a free attachment in arbitrary coordinates -/
namespace WeakUnits.Theta.StepComparison
open Site Cellular GlobularTest
noncomputable section
variable {n : Nat} {I J I' : Type} {K L H T K' L' H' T' A B : SetPre (theta n)}
    {w : (theta n).Obj} {P : Shapes (theta n) J} {v : NatMap A B}
    {s : NerveStep L H I w} {l : NatMap K T} {t : I → T.obj w} {q : SetIso K L}
    {s' : NerveStep L' H' I' w} {l' : NatMap K' T'} {t' : I' → T'.obj w}
    {q' : SetIso K' L'} (u : StepComparison s l t q) (u' : StepComparison s' l' t' q')
    (W : Relative P v)
def rule (R : Layers u.source P) : Rule l t v where
  src := u.source
  membership := u.source_iff
  fill := W.solve R
  boundary := W.boundary R
  prescribed a b e := fun x => congrArg (fun p => NatMap.app p x)
    (W.projects R (a := a) (b := b) e)

theorem rule_natural {R : Layers u.source P} {Q : Layers u'.source P}
    {f : NatMap T T'} (h : Cellular.Maps R Q f) :
    (u.rule W R).Natural (u'.rule W Q) f := by
  refine ⟨h.old,?_⟩
  intro a c b d k g x t
  exact congrArg (fun p => NatMap.app p t) (W.natural (a := a) (c := c) (b := b) (d := d)
    h (NatMap.ext g) k)

end
end WeakUnits.Theta.StepComparison
