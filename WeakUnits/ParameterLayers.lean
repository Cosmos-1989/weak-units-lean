module
public import WeakUnits.CellularNaturality

@[expose] public section

/-! # Labelling a family of attaching pairs over a fixed base -/
namespace WeakUnits.Theta.Cellular
open Site
noncomputable section
variable {C : Cat} {I : Type} {P : Shapes C I} {K L T V : SetPre C}
    {A : Part K} {B : Part L} {R : Layers A P} {Q : Layers B P}
/-- Index each attaching pair also by the prescribed map on its
entire cell. The well-founded weight still depends only on the shape. -/
def Shapes.over (P : Shapes C I) (V : SetPre C) :
    Shapes C (Σ i, NatMap (P.obj i) V) where
  obj i := P.obj i.1
  rim i := P.rim i.1
  rank i := P.rank i.1

def Layers.over (R : Layers A P) (b : NatMap K V) : Layers A (P.over V) where
  has i p := R.has i.1 p ∧ p.seq b = i.2
  cover s h := by
    obtain ⟨i,p,e,t,u,w⟩ := R.cover s h
    exact ⟨⟨i,p.seq b⟩,p,⟨e,rfl⟩,t,u,w⟩
  disjoint h t k := R.disjoint h.1 t k
  separate := by
    rintro x ⟨i,a⟩ ⟨j,c⟩ p q ⟨g,e₁⟩ ⟨h,e₂⟩ s t u v e
    obtain ⟨rfl,d,f⟩ := R.separate g h s t u v e
    have a' : a = c := e₁.symm.trans
      ((congrArg (fun k : NatMap (P.obj i) K => k.seq b) (eq_of_heq d)).trans e₂)
    exact ⟨congrArg (Sigma.mk i) a',d,f⟩
  lower h k s t a c e := R.lower h.1 k.1 s t a c e

theorem Maps.over {b : NatMap K V} {d : NatMap L V} {f : NatMap K L}
    (h : Maps R Q f) (e : f.seq d = b) :
    Maps (R.over b) (Q.over d) f := by
  refine ⟨h.old,?_⟩
  intro i p k
  exact ⟨h.carries i.1 p k.1,(congrArg p.seq e).trans k.2⟩

end
end WeakUnits.Theta.Cellular
