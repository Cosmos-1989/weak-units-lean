module
public import WeakUnits.FillerFrames
public import WeakUnits.RelativeFibreTest

@[expose] public section

/-! # Extension through a contractible resolution of a point -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

theorem Acyclic.kan (a : Acyclic X) : KanObject X :=
  KanFibration.domain (TrivialFibration.kan a.trivial) (discrete_kan Unit)

theorem of_trivial (t : TrivialFibration (terminate X)) : Acyclic X := by
  intro L W a
  obtain ⟨s,h,_⟩ := t (inc W) a (terminate L).partial (PartialMap.ext fun _ _ => rfl)
  exact ⟨s.global,fun x d => val_eq h x d⟩

theorem Acyclic.pull (a : Acyclic Y) (t : TrivialFibration p) : Acyclic X := by
  intro L W b
  obtain ⟨f,s⟩ := a W (b.post p)
  obtain ⟨q,h,_⟩ := t (inc W) b f.partial (PartialMap.ext fun x d => (s x d).symm)
  exact ⟨q.global,fun x d => val_eq h x d⟩

theorem Acyclic.retract (a : Acyclic Y) (i : Map X Y) (j : Map Y X)
    (h : ∀ {n} (x : X.obj n), j.app (i.app x) = x) : Acyclic X := by
  intro L W b
  obtain ⟨f,s⟩ := a W (b.post i)
  exact ⟨f.thenMap j,fun x d => (congrArg j.app (s x d)).trans (h _)⟩

theorem Acyclic.transfer (a : Acyclic X) (k : KanObject Y) (e : HEquiv p) : Acyclic Y := by
  refine of_trivial ?_
  have t : KanFibration (terminate Y) := by
    intro L U V i d b _ _
    obtain ⟨q,h⟩ := k i d b
    exact ⟨q,h,PartialMap.ext fun _ _ => rfl⟩
  intro L U V i
  exact KanFibration.of_equivalence t
    (HEquiv.cancel_left (g := terminate Y) e (.of_trivial (f := p.thenMap (terminate Y)) a.trivial)) i

theorem Acyclic.map (a : Acyclic X) (b : Acyclic Y) (f : Map X Y) : HEquiv f :=
  HEquiv.cancel_right (.of_trivial b.trivial) (.of_trivial a.trivial)

def basepoint (x : X.obj 0) : Map (discrete Unit) X :=
  ⟨fun _ => X.constant x _,fun u _ => (X.constant_natural x u).symm⟩

abbrev head (x : X.obj 0) := MappingPath.obj (basepoint x)

abbrev finish (x : X.obj 0) := MappingPath.last (basepoint x)

abbrev between (x y : X.obj 0) := (Arc.fibre (finish x) y).toSimp

theorem head_acyclic (k : KanObject X) (x : X.obj 0) : Acyclic (head x) :=
  of_trivial (MappingPath.trivial (basepoint x) k)

theorem finish_kan (k : KanObject X) (x : X.obj 0) : KanFibration (finish x) :=
  MappingPath.fibration (basepoint x) (discrete_kan Unit) k

theorem finish_trivial (a : Acyclic X) (x : X.obj 0) : TrivialFibration (finish x) :=
  KanFibration.of_equivalence (finish_kan a.kan x) (Acyclic.map (head_acyclic a.kan x) a _)
end WeakUnits.Pasting.Fillers
