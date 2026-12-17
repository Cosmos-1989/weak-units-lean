module
public import WeakUnits.WalkTwo

@[expose] public section

/-!
# Three-dimensional evaluations with prescribed lower labels

The lower labelling is fixed. Its image is encoded in the valid values
of each fibre, and the image of an identity three-arrow is prescribed
at every legal source pair. Nothing is required at noncomposable pairs.
-/
namespace WeakUnits.Rewriting
variable {P : Rules} {G : Incidence P.Edge} {Z : Three P}

structure Display3 (G : Incidence P.Edge) (Z : Three P) where
  high : Display G (threeAlgebra Z)
  unit : G.Obj → Cell P → high.Val
  top : high.Val → high.Val → high.Val
  identity : ∀ {i j a}, G.Walk i (Cell.src a) j → high.valid i j (Cell3.id a) (unit i a)
  forms : ∀ {i j} {a b : Cell3 Z} {x y}, high.valid i j a x → high.valid i j b y →
    a.dst = b.src → high.valid i j (a.seq b) (top x y)
  on_edge : ∀ {i j w}, G.Walk i w j → unit i (Cell.id w) = high.id i w
  on_seq : ∀ {i j} {a b : Cell P}, G.Walk i a.src j → G.Walk i b.src j → a.dst = b.src →
    unit i (a.seq b) = high.seq (unit i a) (unit i b)
  on_tensor : ∀ {i j k} {a b : Cell P}, G.Walk i a.src j → G.Walk j b.src k →
    unit i (a.tensor b) = high.tensor (unit i a) (unit j b)
  left : ∀ {i j} {a : Cell3 Z} {x}, high.valid i j a x → top (unit i a.src) x = x
  right : ∀ {i j} {a : Cell3 Z} {x}, high.valid i j a x → top x (unit i a.dst) = x
  assoc : ∀ {i j} {a b c : Cell3 Z} {x y z},
    high.valid i j a x → high.valid i j b y → high.valid i j c z →
    a.dst = b.src → b.dst = c.src → top (top x y) z = top x (top y z)
  inter_v : ∀ {i j} {a b c d : Cell3 Z} {x y u v}, high.valid i j a x → high.valid i j b y →
    high.valid i j c u → high.valid i j d v → a.dst = b.src → c.dst = d.src →
    a.src.dst = c.src.src → high.seq (top x y) (top u v) = top (high.seq x u) (high.seq y v)
  inter_h : ∀ {i j k} {a b c d : Cell3 Z} {x y u v}, high.valid i j a x → high.valid i j b y →
    high.valid j k c u → high.valid j k d v → a.dst = b.src → c.dst = d.src →
    high.tensor (top x y) (top u v) = top (high.tensor x u) (high.tensor y v)

namespace Display3
open Display
variable (D : Display3 G Z)

abbrev Fam := D.high.Family

abbrev base (a : D.Fam) : Cell3 Z := a.base
abbrev src (a : D.Fam) := (D.base a).src
abbrev dst (a : D.Fam) := (D.base a).dst

def idle (x : Cell P) : D.Fam where
  base := Cell3.id x
  get i _ _ := D.unit i x
  ok w := D.identity w

theorem idle_id (l : Word P) : D.idle (Cell.id l) = Family.unit D.high l := by
  refine Family.ext rfl ?_
  intro x y w _
  exact D.on_edge (show G.Walk x l y from w)

theorem idle_seq {a b : Cell P} (h : a.dst = b.src) :
    D.idle (a.seq b) = (D.idle a).seq (D.idle b) := by
  let A := D.idle a
  let B := D.idle b
  have m : (threeAlgebra Z).dst A.base = (threeAlgebra Z).src B.base := h
  apply Family.ext ((Axis.lower_id Z (d := .vertical) (x := a) (y := b) h).symm.trans
    (Family.base_seq m).symm)
  intro i j w t
  have u : G.Walk i a.src j := by
    change G.Walk i (a.seq b).src j at w
    rwa [Cell.src_seq h] at w
  have v := Family.advance m u
  exact (D.on_seq u v h).trans (Family.seq_get m t u v).symm

theorem idle_tensor (a b : Cell P) : D.idle (a.tensor b) = (D.idle a).tensor (D.idle b) := by
  refine Family.ext (Axis.lower_id Z (d := .horizontal) (x := a) (y := b) trivial).symm ?_
  intro i j _ t
  obtain ⟨k,u,v⟩ := Family.middle (D.idle a) (D.idle b) t
  exact (D.on_tensor (a := a) (b := b) u v).trans
    (Family.tensor_get (a := D.idle a) (b := D.idle b) t u v).symm

noncomputable def identities : Algebra.Hom (free P) D.high.algebra where
  app := D.idle
  src _ := rfl
  dst _ := rfl
  unit := D.idle_id
  seq _ _ := D.idle_seq
  tensor := D.idle_tensor

variable {D} {a b c d : D.Fam} {i j : G.Obj}

theorem next (e : D.dst a = D.src b) (w : G.Walk i (D.src a).src j) :
    G.Walk i (D.src b).src j := by
  rw [← e,← (D.base a).parallel.1]; exact w

theorem same_start (e : D.dst a = D.src b) :
    (D.src a).src = ((D.base a).seq (D.base b)).src.src := by
  rw [Cell3.src_seq e]

noncomputable def compose (D : Display3 G Z) (a b : D.Fam) (e : D.dst a = D.src b) : D.Fam where
  base := (D.base a).seq (D.base b)
  get i j w :=
    let v : G.Walk i (D.src a).src j := (same_start e).symm ▸ w
    D.top (a.get i j v) (b.get i j (next e v))
  ok _ := D.forms (a.ok _) (b.ok _) e

noncomputable def seq (D : Display3 G Z) (a b : D.Fam) : D.Fam := by
  classical
  exact if h : D.dst a = D.src b then D.compose a b h else a

theorem base_top (h : D.dst a = D.src b) :
    D.base (D.seq a b) = (D.base a).seq (D.base b) := by
  rw [seq,dite_eq_left h]; rfl

theorem seq_get (h : D.dst a = D.src b) (w : G.Walk i (D.src (D.seq a b)).src j)
    (u : G.Walk i (D.src a).src j) (v : G.Walk i (D.src b).src j) :
    (D.seq a b).get i j w = D.top (a.get i j u) (b.get i j v) := by
  revert w
  rw [seq,dite_eq_left h]
  intro; rfl

end Display3
end WeakUnits.Rewriting
