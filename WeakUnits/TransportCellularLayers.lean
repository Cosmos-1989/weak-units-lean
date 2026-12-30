module
public import WeakUnits.CellularNaturality
public import WeakUnits.StepComparison

@[expose] public section

/-! # Changing coordinates in a common family of attaching pairs -/
namespace WeakUnits.Theta.Cellular
open Site
noncomputable section
variable {C : Cat} {H K L M : SetPre C} {I : Type}
    {P : Shapes C I} {A : Part H} {B : Part K}
def inversePart (u : SetIso L H) (A : Part H) : Part L where
  has s := A.has (u.to.app s)
  stable f := by
    intro s h
    rw [u.to.natural]
    exact A.stable f h

/-- A change of the ambient presheaf leaves each attaching pair
unchanged. It acts only on the characteristic maps. -/
def Layers.transport (R : Layers A P) (u : SetIso L H) :
    Layers (inversePart u A) P where
  has i p := R.has i (p.seq u.to)
  cover := by
    intro x s h
    obtain ⟨i,p,j,t,k,v⟩ := R.cover (u.to.app s) h
    refine ⟨i,p.seq u.inv,?_,t,k,?_⟩
    · have e : (p.seq u.inv).seq u.to = p := NatMap.ext fun t => u.right _
      rw [e]
      exact j
    exact (congrArg u.inv.app v).trans (u.left s)
  disjoint h t k := R.disjoint h t k
  separate := by
    intro x i j p q f g t w a b e
    obtain ⟨rfl,c,d⟩ := R.separate f g t w a b (congrArg u.to.app e)
    have k := eq_of_heq c
    refine ⟨rfl,heq_of_eq ?_,d⟩
    apply NatMap.ext
    intro y s
    exact (u.left _).symm.trans ((congrArg u.inv.app
      (congrArg (fun r => NatMap.app r s) k)).trans (u.left _))
  lower h k s t a b e := R.lower h k s t a b (congrArg u.to.app e)

theorem Maps.transport {f : NatMap H K} {g : NatMap L M}
    {R : Layers A P} {Q : Layers B P} (h : Maps R Q f)
    {u : SetIso L H} {v : SetIso M K} (e : u.to.seq f = g.seq v.to) :
    Maps (R.transport u) (Q.transport v) g := by
  constructor
  · intro x s t
    change B.has ((g.seq v.to).app s)
    rw [← e]
    exact h.old _ t
  intro i p k
  change Q.has i ((p.seq g).seq v.to)
  have j : ((p.seq g).seq v.to) = (p.seq u.to).seq f :=
    congrArg p.seq e.symm
  rw [j]
  exact h.carries i _ k

end
end WeakUnits.Theta.Cellular
