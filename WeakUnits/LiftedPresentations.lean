module
public import WeakUnits.TransportActiveLifts
public import WeakUnits.TotalLifts
public import WeakUnits.ActiveFibre

@[expose] public section

/-! # Natural bijection on labelled presentations of a fixed total -/
namespace WeakUnits.Theta.NerveStep
open Site Collapse Expansion
noncomputable section
variable {n : Nat} {X Y : SetPre (theta n)} {f : NatMap X Y}
    {r : X.obj (topGlobe n).obj}
theorem Pulls.reduced (h : Pulls f) : Reduced f := by
  intro x z d y u k t e
  obtain ⟨b,g,_⟩ := h z u (active_of_split _ k) t e
  exact d u k b g.1

namespace Lift
variable (h : Pulls f)

def push (p : Fibre X r) : Fibre Y (f.app r) where
  shape := p.shape
  label := f.app p.label
  nd := Pulls.reduced h _ p.nd
  over := (f.natural _ _).symm.trans (congrArg f.app p.over)

include h in
theorem lifts (q : Fibre Y (f.app r)) :
    Lifts f ((topGlobe n).arrow q.shape) r q.label :=
  h r _ ((topGlobe n).active _) q.label q.over

def back (q : Fibre Y (f.app r)) : Fibre X r where
  shape := q.shape
  label := (lifts h q).choose
  nd := reflects (p := f) (((lifts h q).choose_spec.1.2).symm ▸ q.nd)
  over := (lifts h q).choose_spec.1.1

theorem right_label (q : Fibre Y (f.app r)) :
    f.app (back h q).label = q.label := (lifts h q).choose_spec.1.2

theorem right (q : Fibre Y (f.app r)) : push h (back h q) = q :=
  Fibre.ext (congrArg (Sigma.mk q.shape) (right_label h q))

theorem left (p : Fibre X r) : back h (push h p) = p :=
  Fibre.ext (congrArg (Sigma.mk p.shape)
    ((lifts h (push h p)).choose_spec.2 p.label ⟨p.over,rfl⟩).symm)

end Lift

end
end WeakUnits.Theta.NerveStep
