module
public import WeakUnits.CoordinateLifting
public import WeakUnits.SuccessiveSubstitutions

@[expose] public section

/-! # From substituted generators to maps of the original skeleta -/
namespace WeakUnits.Theta.NerveStep
open Site Collapse
noncomputable section
variable {n : Nat} {A B C D : SetPre (theta n)} {J K : Type} {w : (theta n).Obj}
    {s : NerveStep A B J w} {t : NerveStep C D K w}
variable {P Q R T : SetPre (theta n)}
    {l : NatMap P Q} {m : NatMap R T} {u : J → Q.obj w} {v : K → T.obj w}
    {e : SetIso P A} {d : SetIso R C} {a : NatMap A C} {b : NatMap B D} {k : J → K}
/-- Read substitution equations back from any comparison coordinates. -/
theorem Subst.out (h : s.Subst t a k b) (p : StepComparison s l u e)
    (q : StepComparison t m v d) :
    Respects l u m v (e.to.seq (a.seq d.inv)) (p.target.to.seq (b.seq q.target.inv)) k := by
  constructor
  · apply NatMap.ext
    intro x z
    have r := congrArg (fun g : NatMap P B => g.app z) p.square
    have g := congrArg (fun f : NatMap R D => f.app (d.inv.app (a.app (e.to.app z)))) q.square
    change q.target.to.app (m.app (d.inv.app (a.app (e.to.app z)))) =
      t.inc.app (d.to.app (d.inv.app (a.app (e.to.app z)))) at g
    rw [d.right] at g
    exact (congrArg (fun t => q.target.inv.app (b.app t)) r).trans
      ((congrArg q.target.inv.app ((h.lower_map _).trans g.symm)).trans (q.target.left _))
  intro i
  exact (congrArg (fun t => q.target.inv.app (b.app t)) (p.onCell i)).trans
    ((congrArg q.target.inv.app ((h.top _).trans (q.onCell _).symm)).trans (q.target.left _))

theorem Respects.old {a : NatMap P R} {b : NatMap Q T}
    (h : Respects l u m v a b k) {x} (z : P.obj x) :
    b.app (l.app z) = m.app (a.app z) :=
  congrArg (fun f : NatMap P T => f.app z) h.1

end
end WeakUnits.Theta.NerveStep
