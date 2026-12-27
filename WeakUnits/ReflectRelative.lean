module
public import WeakUnits.EquivalenceOnFibres
public import WeakUnits.HomotopyClasses

@[expose] public section

/-! # Reflection of relative connectivity by an equivalent square of fibrations -/
namespace WeakUnits.Pasting.Arc
variable {X Y A B : Simp} {p : Map X Y} {u : Map A B}

variable {f : Map X A} {g : Map Y B}

/-- Both vertical maps are fibrations. Simultaneous changes of the
    total space and the base reflect path components of strict fibres. -/
theorem reflect_relative (h : ∀ {n} (t : X.obj n), u.app (f.app t) = g.app (p.app t))
    (k : KanFibration p) (l : KanFibration u) (a : KanObject Y) (b : KanObject B)
    (v : HEquiv f) (w : HEquiv g)
    {x y : X.obj 0} (e : p.app x = p.app y) (r : Rel u (f.app x) (f.app y)) :
    Rel p x y := by
  let t := Over.map (f := f) (g := g) p u h (x := p.app y) (y := g.app (p.app y)) rfl
  have q : HEquiv t := Over.equiv _ _ _ _ k l a b v w
  let i : (fibre p (p.app y)).toSimp.obj 0 := ⟨x,e.trans (Y.constant_zero _).symm⟩
  let j : (fibre p (p.app y)).toSimp.obj 0 := ⟨y,(Y.constant_zero _).symm⟩
  exact from_fibre (v := i) (w := j) (q.one (to_fibre r))

end WeakUnits.Pasting.Arc
