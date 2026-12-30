module
public import WeakUnits.PullbackOfEquivalences

@[expose] public section

/-! # Transport of a based homotopy fibre under a commuting square of equivalences -/
namespace WeakUnits.Pasting.Fillers
variable {X Y A B : Simp} {p : Map X A} {q : Map Y B} {f : Map X Y} {g : Map A B}
    (s : ∀ {n} (x : X.obj n), q.app (f.app x) = g.app (p.app x)) (a : A.obj 0)

def toFibre : Map (obstruction p a) (obstruction q (g.app a)) :=
  Fork.onSquare (f := transportHead a g) (p := finish a)
    (a := finish (g.app a)) (fun _ => rfl) s

theorem toFibre_projection :
    (toFibre s a).thenMap (Fork.last _ _) = (Fork.last (finish a) p).thenMap f := rfl

theorem toFibre_equiv (kx : KanObject X) (ky : KanObject Y) (ka : KanObject A)
    (kb : KanObject B) (ef : HEquiv f) (eg : HEquiv g) :
    HEquiv (toFibre s a) :=
  Fork.onSquare_equiv (p := finish a) (q := p) (a := finish (g.app a)) (b := q)
    (f := transportHead a g) (g := f) (h := g) (fun _ => rfl) s
    (finish_kan ka _) (finish_kan kb _) kx ky ka kb
    (Acyclic.map (head_acyclic ka _) (head_acyclic kb _) _) ef eg

end WeakUnits.Pasting.Fillers
