module
public import WeakUnits.LiftedRefinements

@[expose] public section

/-! # Rigidity and the proper suborder are invariant under unique active lifting -/
namespace WeakUnits.Theta.NerveStep
open Site Collapse Expansion
noncomputable section
variable {n : Nat} {X Y : SetPre (theta n)} {f : NatMap X Y}
    {r : X.obj (topGlobe n).obj}
namespace Lift
variable (h : Pulls f)
theorem rigid (r : X.obj (topGlobe n).obj) (h : Pulls f) :
    Fibre.Rigid X r ↔ Fibre.Rigid Y (f.app r) := by
  constructor
  · intro t p q u v a b s k
    exact t (back h p) (back h q) u v a b (back_along h a s) (back_along h b k)
  intro t p q u v a b s k
  exact t (push h p) (push h q) u v a b ((along h a).mpr s) ((along h b).mpr k)

def comparison (r : X.obj (topGlobe n).obj) :
    FibreChange (N := X) (M := Y) r (f.app r) where
  all := order h r
  restrict _ := Iff.rfl
  rigid := (rigid r h).mp

theorem proper_iff (p : Fibre X r) : (push h p).Proper ↔ p.Proper := Iff.rfl

theorem proper_back (p : Fibre Y (f.app r)) : (back h p).Proper ↔ p.Proper := Iff.rfl

end Lift
end
end WeakUnits.Theta.NerveStep
