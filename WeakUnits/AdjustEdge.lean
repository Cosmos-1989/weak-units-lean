module
public import WeakUnits.EdgeBorder
public import WeakUnits.LiftEdge

@[expose] public section

/-! # Changing both endpoints of a lift inside their strict fibre components -/
namespace WeakUnits.Pasting.Arc
open Cylinder (const)
open Track
variable {X Y Z W : Simp} {p : Map X Y} {q : Map Z W} {a b c d : X.obj 0}
  {u v : X.obj 1} {w : Y.obj 1} {A B : Type}

theorem adjust (k : KanFibration p)
    (l : Rel p (atEnd u 0) a) (r : Rel p (atEnd u 1) b) :
    ∃ v : X.obj 1, atEnd v 0 = a ∧ atEnd v 1 = b ∧ p.app v = p.app u := by
  obtain ⟨x,x₀,x₁,h⟩ := l.compress k
  obtain ⟨y,y₀,y₁,g⟩ := r.compress k
  have start : Track.along (bars x y) 0 = (across u).restr inc := by
    apply PartialMap.ext
    rintro n t (rfl|rfl)
    · exact (pull_end x 0 n).symm.trans ((congrArg (fun z => X.constant z n) x₀).trans
        (pull_end u 0 n))
    exact (pull_end y 0 n).symm.trans ((congrArg (fun z => X.constant z n) y₀).trans
      (pull_end u 1 n))
  have sides : (bars x y).post p = (cylinder (across (p.app u))).restr (mono inc) := by
    have eq (z : X.obj 1) (i : Fin 2) (t : Still p z) (v : atEnd z 0 = atEnd u i)
        {n} (f : Arrow n 1) : p.app (X.act f z) = Y.act (const i n) (p.app u) := by
      exact (p.natural f z).trans ((congrArg (Y.act f) (t.atEnd 0)).trans
        ((Y.constant_natural _ f).trans
          ((congrArg (fun s => Y.constant s n) ((congrArg p.app v).trans
            (natural p u i))).trans (pull_end _ i n))))
    apply PartialMap.ext
    rintro n ⟨t,s⟩ (e|e)
    · change t = const 0 n at e
      subst t
      exact eq x 0 h x₀ s
    change t = const 1 n at e
    subst t
    exact eq y 1 g y₀ s
  obtain ⟨z,m,_,d⟩ := Track.lift k inc 0 _ _ _ start sides
    (PartialMap.ext fun t _ => p.natural t u)
  let v := z.val (m := 1) (Arrow.ident 1,const 1 1) trivial
  have e (i) (b : ends.has (const i 0)) :
      atEnd v i = (bars x y).val (m := 0) (const i 0,const 1 0) b :=
    (z.natural (const i 0) (Arrow.ident 1,const 1 1) trivial).symm.trans
      (val_eq m (const i 0,const 1 0) b)
  exact ⟨v,(e 0 (.inl rfl)).trans x₁,(e 1 (.inr rfl)).trans y₁,
    (val_eq d (Arrow.ident 1,const 1 1) trivial).trans (Y.ident _)⟩

end WeakUnits.Pasting.Arc
