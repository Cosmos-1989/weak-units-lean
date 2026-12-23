module
public import WeakUnits.HeadPullback
public import WeakUnits.PathFibre

@[expose] public section

/-! # Fibres of acyclic resolutions are path spaces -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

open Arc (fibre atEnd)

theorem acyclic_fibre (t : TrivialFibration p) (y : Y.obj 0) :
    Acyclic (fibre p y).toSimp := by
  intro L W a
  let z := (terminate L).thenMap (basepoint y)
  obtain ⟨s,v,w⟩ := t (inc W) (a.post (fibre p y).incl) z.partial
    (PartialMap.ext fun q d => (a.val q d).property)
  exact ⟨⟨fun q => ⟨s.val q trivial,val_eq w q trivial⟩,
    fun u q => Subtype.ext (s.natural u q trivial)⟩,fun q d => Subtype.ext (val_eq v q d)⟩

theorem between_kan (t : KanObject X) (x y : X.obj 0) : KanObject (between x y) :=
  Over.kan _ (finish_kan t x) _

/-- Every map between acyclic resolutions over a common Kan base induces
    a homotopy equivalence on their strict fibres. -/
theorem fibres_over {Z : Simp} {f : Map X Z} {g : Map Y Z} (l : KanFibration f)
    (u : KanFibration g) (v : KanObject Z) (a : Acyclic X) (b : Acyclic Y)
    (h : ∀ {n} (t : X.obj n), g.app (p.app t) = f.app t) (z : Z.obj 0) :
    HEquiv (Over.map (f := p) (g := identity Z) f g h (x := z) rfl) :=
  Over.equiv _ _ _ _ l u v v (a.map b _) ⟨identity _,.refl _,.refl _⟩

theorem path_model (a : Acyclic X) (t : KanFibration p) (v : KanObject Y)
    (x : X.obj 0) (y : Y.obj 0) :
    ∃ f : Map (fibre p y).toSimp (between (p.app x) y), HEquiv f := by
  have r : KanFibration (finish x) := finish_kan a.kan x
  have c : Acyclic (head x) := head_acyclic a.kan x
  have m : KanFibration ((finish x).thenMap p) := Bar.Diagram.NatMap.kan_seq r t
  have e := fibres_over (p := finish x) m t v c a (fun _ => rfl) y
  have j := fibres_over (p := transportHead x p) m (finish_kan v _) v c
    (head_acyclic v _) (fun _ => rfl) y
  obtain ⟨g,i,b⟩ := e
  exact ⟨_,HEquiv.comp (f := g) ⟨_,b,i⟩ j⟩

def betweenMap (p : Map X Y) (x y : X.obj 0) : Map (between x y) (between (p.app x) (p.app y)) :=
  Over.map (f := transportHead x p) (g := p) _ _ (fun _ => rfl) rfl

theorem between_equiv (a : KanObject X) (b : KanObject Y) (e : HEquiv p) (x y : X.obj 0) :
    HEquiv (betweenMap p x y) :=
  Over.equiv (f := transportHead x p) (g := p) (finish x) (finish (p.app x))
    (fun _ => rfl) (x := y) rfl (finish_kan a x) (finish_kan b _) a b
    (Acyclic.map (head_acyclic a x) (head_acyclic b _) _) e

end WeakUnits.Pasting.Fillers
