module
public import WeakUnits.AcyclicFibres

@[expose] public section

/-! # Computing the obstruction with any acyclic Kan resolution -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

variable {Z : Simp} (x : X.obj 0) (p : Map X Y)

def transportHead : Map (head x) (head (p.app x)) :=
  MappingPath.induced (identity _) p (fun _ => p.natural _ x)

theorem transport_lifts (k : KanFibration p) : TrivialFibration (transportHead x p) := by
  intro L U V i b c h
  let r := MappingPath.first (basepoint (p.app x))
  let q := Fork.make (c.post r) c (f := identity _) (g := r) rfl
  obtain ⟨s,u,v⟩ := MappingPath.init_lift (f := basepoint x) (g := basepoint (p.app x))
    (identity _) p (fun _ => p.natural _ x) k i b q
    (PartialMap.ext fun z d => Fork.Pair.ext (Subsingleton.elim (α := Unit) _ _) (val_eq h z d))
  exact ⟨s,u,PartialMap.ext fun z d => congrArg Fork.Pair.snd (val_eq v z d)⟩

abbrev obstruction (u : Map Z Y) (y : Y.obj 0) := Fork.obj (finish y) u

/-- In a strict pullback along a fibration with acyclic domain, a path
    starting at the chosen vertex models the homotopy fibre. -/
theorem resolution {u : Map Z Y} (a : Acyclic X) (k : KanFibration p)
    (h : Acyclic (obstruction u (p.app x))) : Acyclic (Fork.obj p u) := by
  intro L W b
  let d := b.post (Fork.first p u)
  obtain ⟨r,_,s⟩ := finish_trivial a x (show Below (empty L) W from fun _ l => False.elim l)
    ⟨fun _ l => False.elim l,fun _ _ l => False.elim l⟩ d
    (PartialMap.ext fun _ l => False.elim l)
  let z := b.post (Fork.last p u)
  have e : (r.post (transportHead x p)).post (finish (p.app x)) = z.post u :=
    PartialMap.ext fun t w => (congrArg p.app (val_eq s t w)).trans (b.val t w).meet
  obtain ⟨f,v⟩ := h W (Fork.make _ _ e)
  obtain ⟨q,i,j⟩ := transport_lifts x p k (inc W) r
    (f.partial.post (Fork.first _ _))
    (PartialMap.ext fun t w => congrArg Fork.Pair.fst (v t w).symm)
  have g : (q.post (finish x)).post p = (f.partial.post (Fork.last _ _)).post u :=
    PartialMap.ext fun t w => (congrArg (finish (p.app x)).app (val_eq j t w)).trans (f.app t).meet
  exact ⟨(Fork.make _ _ g).global,fun t w => Fork.Pair.ext
    ((congrArg (finish x).app (val_eq i t w)).trans (val_eq s t w))
    (congrArg (Fork.last (finish (p.app x)) u).app (v t w))⟩
end WeakUnits.Pasting.Fillers
