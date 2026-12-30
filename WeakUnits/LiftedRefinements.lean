module
public import WeakUnits.LiftedPresentations
public import WeakUnits.FibreChange

@[expose] public section

/-! # Reflection of each refinement operator at a fixed total -/
namespace WeakUnits.Theta.NerveStep
open Site Collapse Expansion
noncomputable section
variable {n : Nat} {X Y : SetPre (theta n)} {f : NatMap X Y}
    {r : X.obj (topGlobe n).obj}
namespace Lift
variable (h : Pulls f)
include h in
theorem injective_over {x} {a b : X.obj x}
    (e : total (X := X) a = total (X := X) b) (u : f.app a = f.app b) : a = b :=
  (h _ _ ((topGlobe n).active x) (f.app b) (f.natural _ b).symm).eq
    ⟨e,u⟩ ⟨rfl,rfl⟩

/-- Reflection holds separately for every concrete refinement
operator. -/
theorem along {p q : Fibre X r} {u : (theta n).hom p.shape q.shape}
    (k : (Support.thetaSystem n).active u) :
    Y.res u (push h q).label = (push h p).label ↔ X.res u q.label = p.label := by
  constructor
  · intro e
    exact injective_over h ((total_active (X := X) q.label k).trans (q.over.trans p.over.symm))
      ((f.natural _ _).trans e)
  exact fun e => (f.natural _ _).symm.trans (congrArg f.app e)

theorem back_along {p q : Fibre Y (f.app r)} {u : (theta n).hom p.shape q.shape}
    (k : (Support.thetaSystem n).active u) (e : Y.res u q.label = p.label) :
    X.res u (back h q).label = (back h p).label :=
  (along h (p := back h p) (q := back h q) k).mp
    ((congrArg (Y.res u) (right_label h q)).trans (e.trans (right_label h p).symm))

theorem refines (p q : Fibre X r) :
    p.Refines q ↔ (push h p).Refines (push h q) :=
  ⟨fun ⟨u,k,e⟩ => ⟨u,k,(along h k).mpr e⟩,
    fun ⟨u,k,e⟩ => ⟨u,k,(along h k).mp e⟩⟩

def order (r : X.obj (topGlobe n).obj) :
    CutMaps.OrderIso (Fibre.all X r) (Fibre.all Y (f.app r)) where
  to := push h
  reflect := refines h
  inj := fun {p q} e => (left h p).symm.trans ((congrArg (back h) e).trans (left h q))
  onto q := ⟨_,right h q⟩

end Lift
end
end WeakUnits.Theta.NerveStep
