module
public import WeakUnits.CellularNaturality

@[expose] public section

/-! # Transport of attaching layers to a higher theta site by precomposition -/
namespace WeakUnits.Theta
open Site
namespace Cellular
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

variable {I : Type} {T V : SetPre C}

variable {P : Shapes C I} {R : Layers A P} {U : Fillers P T} {a : Label A T}


variable {D : Cat} (F : Fun D C)

def Shapes.pull (P : Shapes C I) : Shapes D I where
  obj i := (P.obj i).pull F
  rim i := (P.rim i).pull F
  rank := P.rank

def Layers.pull (R : Layers A P) : Layers (A.pull F) (P.pull F) where
  has i p := ∃ q, R.has i q ∧ p = q.pull F
  cover := by
    intro x s h
    obtain ⟨i,q,k,t,b,rfl⟩ := R.cover s h
    exact ⟨i,q.pull F,⟨q,k,rfl⟩,t,b,rfl⟩
  disjoint := by
    rintro x i _ ⟨q,k,rfl⟩ t h
    exact R.disjoint k t h
  separate := by
    rintro x i j _ _ ⟨p,k,rfl⟩ ⟨q,l,rfl⟩ s t h u e
    obtain ⟨rfl,w,z⟩ := R.separate k l s t h u e
    cases eq_of_heq w
    exact ⟨rfl,HEq.rfl,z⟩
  lower := by
    rintro x i j _ _ ⟨p,k,rfl⟩ ⟨q,l,rfl⟩ s t h u e
    exact R.lower k l s t h u e

theorem Maps.pull {B : Part L} {Q : Layers B P} {f : NatMap K L} (m : Maps R Q f) :
    Maps (R.pull F) (Q.pull F) (f.pull F) := by
  refine ⟨fun s k => m.old s k,?_⟩
  rintro i _ ⟨p,k,rfl⟩
  exact ⟨_,m.carries _ _ k,rfl⟩

theorem Shapes.raise {n : Nat} {P : Shapes (theta n) I}
    (k : ∀ i, SegalTest (P.rim i) (full _)) (i : I) :
    SegalTest ((P.pull (Reduction.top n).r).rim i) (full _) :=
  SegalTest.raise (k i)
end Cellular
end WeakUnits.Theta
