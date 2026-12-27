module
public import WeakUnits.EvaluatedHomotopy

@[expose] public section

/-! # The cell fibre and the space of relative paths are homotopy equivalent -/
namespace WeakUnits.Pasting.Over
open Arc (fibre atEnd)
open PathObject Fillers Fillers.Moving
open Theta.Indexed (Extensions)
variable {X Y A B Z : Simp} {m n : Nat}

namespace Path
variable {P Q : Over Z} {a b : Hom P Q} (H : Path a b)

variable (e : Fin 2 → Q.space.obj 0) (w : Z.obj 1) (h : ∀ i, Q.proj.app (e i) = atEnd w i)
variable (c : w = Z.constant (Q.proj.app (e 1)) 1)
variable (d : Q.proj.app (e 1) = atEnd w 0)

theorem at_start (c : w = Z.constant (Q.proj.app (e 1)) 1) (x : (ending b e).obj m) :
    (Moving.start Q.proj w (mark Q.proj w e h 1)).app ((H.anchored e w h c).app x) =
      (initial a b e w d).app x := Subtype.ext (H.begins _)

def toDouble (c : w = Z.constant (Q.proj.app (e 1)) 1) :
    Map (atPair a b e w h d) (double Q.proj w e h) :=
  Over.map (f := H.anchored e w h c) (g := identity _) (initial a b e w d)
    (Moving.start Q.proj w (mark Q.proj w e h 1)) (H.at_start e w h d c) rfl

def toRelative (c : w = Z.constant (Q.proj.app (e 1)) 1) :
    Map (atPair a b e w h d) (Extensions Q.proj e w) :=
  (H.toDouble e w h d c).thenMap (extract _ _ _ _)

theorem relative_equiv (c : w = Z.constant (Q.proj.app (e 1)) 1)
    (k : KanFibration Q.proj) (s : KanFibration (paired a b))
    (t : HEquiv b.map) : HEquiv (H.toRelative e w h d c) := by
  have z : Acyclic (ending b e) := acyclic_fibre (end_trivial a b k s t) _
  have q : HEquiv (H.toDouble e w h d c) :=
    fibres_over (p := H.anchored e w h c) (initial_kan a b e w d s)
      (start_kan _ _ _ k) (Over.kan _ k _) z (fixed_acyclic _ _ _ k)
      (H.at_start e w h d c) _
  exact q.comp (HEquiv.of_iso (Moving.iso _ _ _ _).symm)

def edge (x : P.space.obj 0) : Q.space.obj 1 := H.run (P.space.constant x 1) (Arrow.ident 1)

theorem read (c : w = Z.constant (Q.proj.app (e 1)) 1) (x : (atPair a b e w h d).obj 0) :
    Theta.Indexed.underlying ((H.toRelative e w h d c).app x) = H.edge x.val.val := rfl

end Path

end WeakUnits.Pasting.Over
