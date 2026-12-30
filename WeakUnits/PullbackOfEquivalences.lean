module
public import WeakUnits.AcyclicResolution

@[expose] public section

/-! # Invariance of pullbacks of Kan fibrations under a map of cospans -/
namespace WeakUnits.Pasting.Fork
open MappingPath
variable {X Y Z A B C : Simp}
    {p : Map X Z} {q : Map Y Z} {a : Map A C} {b : Map B C}
    {f : Map X A} {g : Map Y B} {h : Map Z C}
    (s : ∀ {n} (x : X.obj n), a.app (f.app x) = h.app (p.app x))
    (t : ∀ {n} (y : Y.obj n), b.app (g.app y) = h.app (q.app y))

def onSquare : Map (obj p q) (obj a b) :=
  pair ((Fork.first p q).thenMap f) ((Fork.last p q).thenMap g)
    (fun r => (s _).trans ((congrArg h.app r.meet).trans (t _).symm))

theorem onSquare_equiv (kp : KanFibration p) (ka : KanFibration a)
    (ky : KanObject Y) (kb : KanObject B) (kz : KanObject Z) (kc : KanObject C)
    (ef : HEquiv f) (eg : HEquiv g) (eh : HEquiv h) : HEquiv (onSquare s t) := by
  refine by_fibres (Fork.last p q) (Fork.last a b) (fun _ => rfl)
    (right_kan kp) (right_kan ka) ky kb eg ?_
  intro y
  apply HEquiv.cancel_right (first_equiv (p := a) (q := b) (g.app y))
  exact (first_equiv (p := p) (q := q) y).comp
    (Over.equiv (f := f) (g := h) p a s (x := q.app y) (t y).symm kp ka kz kc ef eh)

end WeakUnits.Pasting.Fork
