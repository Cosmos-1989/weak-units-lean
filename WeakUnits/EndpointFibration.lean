module
public import WeakUnits.FibrationOnFibres

@[expose] public section

/-! # Fibrations of parallel pairs with a fixed final endpoint -/
namespace WeakUnits.Pasting.Over
open Arc (fibre atEnd)
open PathObject Fillers Fillers.Moving
open Theta.Indexed (Extensions)
variable {X Y A B Z : Simp} {m n : Nat}

variable {P Q : Over Z} (a b : Hom P Q)

def paired : Map P.space (Fork.obj Q.proj Q.proj) :=
  Fork.pair a.map b.map (fun t => (a.base t).trans (b.base t).symm)

theorem end_trivial (k : KanFibration Q.proj) (s : KanFibration (paired a b))
    (t : HEquiv b.map) : TrivialFibration b.map :=
  KanFibration.of_equivalence
    (Bar.Diagram.NatMap.kan_seq s (MappingPath.right_kan k)) t

variable (e : Fin 2 → Q.space.obj 0) (w : Z.obj 1) (h : ∀ i, Q.proj.app (e i) = atEnd w i)

abbrev ending := (fibre b.map (e 1)).toSimp

variable (d : Q.proj.app (e 1) = atEnd w 0)

def initial : Map (ending b e) (side Q.proj w 0) :=
  Over.map (f := a.map) (g := Q.proj) b.map Q.proj
    (fun x => (a.base x).trans (b.base x).symm)
    (x := e 1) d

theorem initial_kan (s : KanFibration (paired a b)) :
    KanFibration (initial a b e w d) :=
  Over.corner_kan _ _ (fun x => (a.base x).trans (b.base x).symm) _ s

abbrev atPair := (fibre (initial a b e w d) (mark Q.proj w e h 0)).toSimp

end WeakUnits.Pasting.Over
