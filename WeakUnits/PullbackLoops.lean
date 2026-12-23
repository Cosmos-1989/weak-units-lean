module
public import WeakUnits.MonodromyFibre
public import WeakUnits.EdgeCompression

@[expose] public section

/-! # The image of a loop in a pullback and homotopy invariance of trivial transport -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

open Arc (Rel atEnd fibre)
open Cylinder (const)
variable {Z : Simp} {f g : Map Z Y}

/-- The first coordinates of two points connected over a loop in the
    parameter have the same component in the original fibre. -/
def TrivialAction (p : Map X Y) (f : Map Z Y) :=
  ∀ x y : (Fork.obj p f).obj 0, x.snd = y.snd →
    (Fork.obj p f).cls x = (Fork.obj p f).cls y → Rel p x.fst y.fst

theorem TrivialAction.fixed (h : TrivialAction p f) (x : (Fork.obj p f).obj 0) :
    FixedByLoops (Fork.last p f) x := by
  intro t e a
  let q := Fork.last p f
  let z := q.app x
  let u : (fibre q z).toSimp.obj 0 := ⟨x,(Z.constant_zero z).symm⟩
  let v : (fibre q z).toSimp.obj 0 := ⟨t,e.trans (Z.constant_zero z).symm⟩
  apply Arc.from_fibre (v := u) (w := v)
  apply HEquiv.one (MappingPath.first_equiv z)
  exact Arc.to_fibre (h x t e.symm a)

theorem constant_action (p : Map X Y) (y : Y.obj 0) :
    TrivialAction p ((terminate Z).thenMap (basepoint y)) := by
  intro x t _ e
  have h : Components.Path (Fork.obj p ((terminate Z).thenMap (basepoint y))).edges x t :=
    Quotient.exact e
  exact h.map Fork.Pair.fst (by
    rintro _ _ ⟨u,rfl,rfl⟩
    exact ⟨u.fst,rfl,rfl,y,u.meet⟩)

theorem move_action (k : KanFibration p) (s : Map (Track.slab Z) Y) (i j : Fin 2)
    (u : ∀ {m} (z : Z.obj m), s.app (z,const i m) = f.app z)
    (v : ∀ {m} (z : Z.obj m), s.app (z,const j m) = g.app z)
    (r : TrivialAction p g) : TrivialAction p f := by
  let E := Fork.obj p f
  let b : Map (Track.slab E) Y :=
    ⟨fun t => s.app (t.1.snd,t.2),fun a t => s.natural a (t.1.snd,t.2)⟩
  obtain ⟨l,d,_,w⟩ := Track.relative (U := empty E) k (Fork.first p f) b i
    (fun t => t.meet.trans (u t.snd).symm) (fun _ h => h.elim)
  let T : Map E (Fork.obj p g) :=
    { app := fun t => ⟨l.app (t,const j _),t.snd,(w t _).trans (v t.snd)⟩
      natural := fun a t => Fork.Pair.ext (l.natural a (t,const j _)) rfl }
  let edge (x : E.obj 0) := l.app (m := 1) (E.constant x 1,Arrow.ident 1)
  have endval (x : E.obj 0) (a) : atEnd (edge x) a = l.app (x,const a 0) :=
    (l.natural (const a 0) (E.constant x 1,Arrow.ident 1)).symm.trans
      (congrArg (fun t => l.app (m := 0) (t,const a 0)) (Arc.constant x a))
  intro x y e h
  have bxy : p.app (edge x) = p.app (edge y) := by
    exact (w (E.constant x 1) (Arrow.ident 1)).trans
      ((congrArg (fun t => s.app (m := 1) (Z.constant t 1,Arrow.ident 1)) e).trans
        (w (E.constant y 1) (Arrow.ident 1)).symm)
  have h' := r (T.app x) (T.app y) e (congrArg T.components h)
  have a := Arc.carry k bxy j i ((Rel.of_eq (endval x j)).trans
    (h'.trans (Rel.of_eq (endval y j).symm)))
  exact (Rel.of_eq ((endval x i).trans (d x)).symm).trans
    (a.trans (Rel.of_eq ((endval y i).trans (d y))))

theorem action_iff (k : KanFibration p) (h : Homotopic f g) :
    TrivialAction p f ↔ TrivialAction p g := by
  induction h with
  | step t =>
    let s : Map (Track.slab Z) Y :=
      ⟨fun x => t.run x.1 x.2,fun u x => t.natural u x.1 x.2⟩
    exact ⟨move_action k s 1 0 t.finish t.start,move_action k s 0 1 t.start t.finish⟩
  | symm _ e => exact e.symm
  | trans _ _ a b => exact a.trans b
end WeakUnits.Pasting.Fillers
