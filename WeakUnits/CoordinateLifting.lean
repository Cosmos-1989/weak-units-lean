module
public import WeakUnits.RaisedActiveLifting

@[expose] public section

/-! # Unique extension for maps of arbitrary free solutions -/
namespace WeakUnits.Theta.NerveStep
open Site Collapse
noncomputable section
variable {n : Nat} {A B C D : SetPre (theta n)} {J K : Type} {w : (theta n).Obj}
    {s : NerveStep A B J w} {t : NerveStep C D K w}
variable {P Q R T : SetPre (theta n)}
    {l : NatMap P Q} {m : NatMap R T} {u : J → Q.obj w} {v : K → T.obj w}
    {e : SetIso P A} {d : SetIso R C} {a : NatMap P R} {b : NatMap Q T} {k : J → K}
/-- Coordinates need only commute on the old part and on the
named generators. Neither index function is assumed injective. -/
def Respects (l : NatMap P Q) (u : J → Q.obj w) (m : NatMap R T) (v : K → T.obj w)
    (a : NatMap P R) (b : NatMap Q T) (k : J → K) : Prop :=
  l.seq b = a.seq m ∧ ∀ i, b.app (u i) = v (k i)

theorem Respects.in_coordinates (h : Respects l u m v a b k)
    (p : StepComparison s l u e) (q : StepComparison t m v d) :
    s.Subst t (e.inv.seq (a.seq d.to)) k (p.target.inv.seq (b.seq q.target.to)) := by
  have left {x} (z : A.obj x) : p.target.inv.app (s.inc.app z) = l.app (e.inv.app z) := by
    have f := congrArg (fun r : NatMap P B => r.app (e.inv.app z)) p.square
    change p.target.to.app (l.app (e.inv.app z)) = s.inc.app (e.to.app (e.inv.app z)) at f
    rw [e.right] at f
    exact (congrArg p.target.inv.app f.symm).trans (p.target.left _)
  constructor
  · apply NatMap.ext
    intro x z
    have f := congrArg (fun r : NatMap P T => r.app (e.inv.app z)) h.1
    have g := congrArg (fun r : NatMap R D => r.app (a.app (e.inv.app z))) q.square
    exact (congrArg (fun t => q.target.to.app (b.app t)) (left z)).trans
      ((congrArg q.target.to.app f).trans g)
  intro i
  have f : p.target.inv.app (s.generator i) = u i :=
    (congrArg p.target.inv.app (p.onCell i).symm).trans (p.target.left _)
  exact (congrArg (fun r => q.target.to.app (b.app r)) f).trans
    ((congrArg q.target.to.app (h.2 i)).trans (q.onCell _))

theorem Respects.lift (h : Respects l u m v a b k)
    (p : StepComparison s l u e) (q : StepComparison t m v d)
    (step : Propagates s t) (base : Pulls a) : Pulls b := by
  have g : Pulls (e.inv.seq (a.seq d.to)) := by
    intro x z
    exact Pulls.seq (Pulls.iso e.symm) (Pulls.seq base (Pulls.iso d)) z
  let f := p.target.inv.seq (b.seq q.target.to)
  have lft : Pulls f := step (h.in_coordinates p q) g
  have eq : p.target.to.seq (f.seq q.target.inv) = b := by
    apply NatMap.ext
    intro x z
    exact (q.target.left _).trans (congrArg b.app (p.target.left z))
  rw [← eq]
  intro x z
  exact Pulls.seq (Pulls.iso p.target) (Pulls.seq lft (Pulls.iso q.target.symm)) z

end
end WeakUnits.Theta.NerveStep
