module
public import WeakUnits.Components
public import WeakUnits.Matching

@[expose] public section

/-!
# From small Segal diagrams to strict products in degree four

Take the vertex and edge graphs over each fixed lower boundary. A binary
diagram has two input restrictions and an output face. For a string of three
and for a rectangle the binary restrictions are face maps from one common
space of labellings, satisfying the face identities *on vertices*. We require
the binary spine map to be bijective on components and the two larger spine
maps only to be surjective on components. In particular no lift of an exact
tuple of vertices and no coherent choice of such lifts is assumed.

The geometric construction of the pullback in Lemma 6.1, its Segal condition,
its truncation and the comparison of its nerve with a complete target are
outside this module. Here we use just the indicated graphs, face identities
and component consequences of the Segal condition.
-/

namespace WeakUnits.Segal

open WeakUnits.Components WeakUnits.Fibres WeakUnits.Globular WeakUnits.Matching

universe u v

/-- Only the vertex and edge information of a space is used. -/
structure Space where
  V : Type v
  graph : Graph V

abbrev Space.π (A : Space) := Pi A.graph

def Space.cls (A : Space) (a : A.V) : A.π := Quotient.mk (classes A.graph) a

/-- A restriction map on vertices that carries edges to edges. -/
structure Face (A B : Space.{v}) where
  val : A.V → B.V
  edge : ∀ x y, A.graph.edge x y → B.graph.edge (val x) (val y)

def Face.map {A B : Space.{v}} (f : Face A B) : A.π → B.π :=
  Quotient.lift (fun x => B.cls (f.val x))
    (fun _ _ p => Quotient.sound (Path.map f.val f.edge p))

/-- Two inputs and the long face. -/
structure Binary (A B C : Space.{v}) where
  lab : Space.{v}
  left : Face lab A
  right : Face lab B
  out : Face lab C

variable {A B C D E F G H K : Space.{v}}

def Binary.spine (p : Binary A B C) (t : p.lab.π) : A.π × B.π :=
  (p.left.map t, p.right.map t)

/-- A three-term string. Each intermediate composite is a common face.
The two restrictions to the whole string give the same long face. -/
structure Triple (p : Binary A B D) (q : Binary D C F)
    (r : Binary B C E) (s : Binary A E F) where
  lab : Space.{v}
  ab : Face lab p.lab
  dc : Face lab q.lab
  bc : Face lab r.lab
  ae : Face lab s.lab
  first : ∀ t, s.left.val (ae.val t) = p.left.val (ab.val t)
  middle : ∀ t, r.left.val (bc.val t) = p.right.val (ab.val t)
  last : ∀ t, r.right.val (bc.val t) = q.right.val (dc.val t)
  front : ∀ t, q.left.val (dc.val t) = p.out.val (ab.val t)
  back : ∀ t, s.right.val (ae.val t) = r.out.val (bc.val t)
  whole : ∀ t, q.out.val (dc.val t) = s.out.val (ae.val t)

def Triple.spine {p : Binary A B D} {q : Binary D C F}
    {r : Binary B C E} {s : Binary A E F} (T : Triple p q r s)
    (t : T.lab.π) : A.π × B.π × C.π :=
  (p.left.map (T.ab.map t), p.right.map (T.ab.map t), q.right.map (T.dc.map t))

/-- A rectangle restricted to its two rows, two columns and their two
binary groupings. Its four generating faces and long face agree strictly. -/
structure Rectangle (p : Binary A B E) (q : Binary C D F) (r : Binary E F K)
    (s : Binary A C G) (t : Binary B D H) (u : Binary G H K) where
  lab : Space.{v}
  ab : Face lab p.lab
  cd : Face lab q.lab
  ef : Face lab r.lab
  ac : Face lab s.lab
  bd : Face lab t.lab
  gh : Face lab u.lab
  tl : ∀ k, s.left.val (ac.val k) = p.left.val (ab.val k)
  tr : ∀ k, t.left.val (bd.val k) = p.right.val (ab.val k)
  bl : ∀ k, s.right.val (ac.val k) = q.left.val (cd.val k)
  br : ∀ k, t.right.val (bd.val k) = q.right.val (cd.val k)
  row1 : ∀ k, r.left.val (ef.val k) = p.out.val (ab.val k)
  row2 : ∀ k, r.right.val (ef.val k) = q.out.val (cd.val k)
  col1 : ∀ k, u.left.val (gh.val k) = s.out.val (ac.val k)
  col2 : ∀ k, u.right.val (gh.val k) = t.out.val (bd.val k)
  whole : ∀ k, r.out.val (ef.val k) = u.out.val (gh.val k)

def Rectangle.spine {p : Binary A B E} {q : Binary C D F} {r : Binary E F K}
    {s : Binary A C G} {t : Binary B D H} {u : Binary G H K} (T : Rectangle p q r s t u)
    (k : T.lab.π) : A.π × B.π × C.π × D.π :=
  (p.left.map (T.ab.map k), p.right.map (T.ab.map k),
   q.left.map (T.cd.map k), q.right.map (T.cd.map k))

/-- The output is an actual long face. Inputs may be moved independently
inside their two prescribed components. -/
def Binary.fills (p : Binary A B C) (x : A.V) (y : B.V) (z : C.V) : Prop :=
  ∃ t, A.cls (p.left.val t) = A.cls x ∧ B.cls (p.right.val t) = B.cls y ∧ p.out.val t = z

theorem Binary.total (p : Binary A B C) (onto : Function.Surjective p.spine)
    (x : A.V) (y : B.V) : ∃ z, p.fills x y z := by
  obtain ⟨t, ht⟩ := onto (A.cls x, B.cls y)
  obtain ⟨v, rfl⟩ := Quotient.exists_rep t
  exact ⟨_, v, congrArg Prod.fst ht, congrArg Prod.snd ht, rfl⟩

theorem Binary.unique (p : Binary A B C) (inj : Function.Injective p.spine)
    {x x' y y' z z'} (hx : (classes A.graph).r x x') (hy : (classes B.graph).r y y')
    (h : p.fills x y z) (h' : p.fills x' y' z') : (classes C.graph).r z z' := by
  obtain ⟨v, hv, kv, rfl⟩ := h
  obtain ⟨w, hw, kw, rfl⟩ := h'
  have e : p.lab.cls v = p.lab.cls w :=
    inj (Prod.ext (hv.trans ((Quotient.sound hx).trans hw.symm))
      (kv.trans ((Quotient.sound hy).trans kw.symm)))
  exact Quotient.exact (congrArg p.out.map e)

variable {I : Type u} {U : I → Space.{v}} {P : Fin 4 → I → I → I → Prop}

/-- Only the small Segal restrictions needed for two strict product laws.
Larger labellings need not be unique even on components. -/
structure Data (U : I → Space.{v}) (P : Fin 4 → I → I → I → Prop) where
  bin : ∀ {i a b c}, P i a b c → Binary (U a) (U b) (U c)
  three : ∀ {i a b c d e f} (ab : P i a b d) (dc : P i d c f)
    (bc : P i b c e) (ae : P i a e f), Triple (bin ab) (bin dc) (bin bc) (bin ae)
  four : ∀ {i j a b c d e f g h k}, i < j →
    ∀ (ab : P j a b e) (cd : P j c d f) (ef : P i e f k)
      (ac : P i a c g) (bd : P i b d h) (gh : P j g h k),
      Rectangle (bin ab) (bin cd) (bin ef) (bin ac) (bin bd) (bin gh)
  bij : ∀ {i a b c} (p : P i a b c),
    Function.Injective (bin p).spine ∧ Function.Surjective (bin p).spine
  onto3 : ∀ {i a b c d e f} (ab : P i a b d) (dc : P i d c f)
    (bc : P i b c e) (ae : P i a e f), Function.Surjective (three ab dc bc ae).spine
  onto4 : ∀ {i j a b c d e f g h k} (ij : i < j)
    (ab : P j a b e) (cd : P j c d f) (ef : P i e f k)
    (ac : P i a c g) (bd : P i b d h) (gh : P j g h k),
    Function.Surjective (four ij ab cd ef ac bd gh).spine

def Data.fill (S : Data U P) : Fill (fun i => (U i).V) P :=
  fun {_ _ _ _} p => (S.bin p).fills

/-- Lifting an entire tuple of input components simultaneously gives both
binary evaluations. The face identities identify the outputs, even before
passing to components. -/
theorem Data.coherent (S : Data U P) :
    Coherence (P := P) (X := fun i => (U i).V) (fun i => classes (U i).graph) S.fill := by
  constructor
  · intro i a b c d e f ab dc bc ae x y z
    let T := S.three ab dc bc ae
    obtain ⟨s, hs⟩ := S.onto3 ab dc bc ae ((U a).cls x, (U b).cls y, (U c).cls z)
    obtain ⟨k, rfl⟩ := Quotient.exists_rep s
    have hx : (U a).cls ((S.bin ab).left.val (T.ab.val k)) = (U a).cls x :=
      congrArg Prod.fst hs
    have hy : (U b).cls ((S.bin ab).right.val (T.ab.val k)) = (U b).cls y :=
      congrArg Prod.fst (congrArg Prod.snd hs)
    have hz : (U c).cls ((S.bin dc).right.val (T.dc.val k)) = (U c).cls z :=
      congrArg Prod.snd (congrArg Prod.snd hs)
    let out := (S.bin ae).out.val (T.ae.val k)
    refine ⟨(S.bin ab).out.val (T.ab.val k), (S.bin bc).out.val (T.bc.val k), out, out,
      ⟨T.ab.val k, hx, hy, rfl⟩,
      ⟨T.dc.val k, congrArg _ (T.front k), hz, T.whole k⟩,
      ⟨T.bc.val k, ?_, ?_, rfl⟩, ⟨T.ae.val k, ?_, congrArg _ (T.back k), rfl⟩,
      (classes (U f).graph).refl _⟩
    · exact (congrArg (U b).cls (T.middle k)).trans hy
    · exact (congrArg (U c).cls (T.last k)).trans hz
    · exact (congrArg (U a).cls (T.first k)).trans hx
  · intro i j a b c d e f g h k ij ab cd ef ac bd gh x y z w
    let T := S.four ij ab cd ef ac bd gh
    obtain ⟨s, hs⟩ := S.onto4 ij ab cd ef ac bd gh
      ((U a).cls x, (U b).cls y, (U c).cls z, (U d).cls w)
    obtain ⟨l, rfl⟩ := Quotient.exists_rep s
    have hx : (U a).cls ((S.bin ab).left.val (T.ab.val l)) = (U a).cls x :=
      congrArg Prod.fst hs
    have hy : (U b).cls ((S.bin ab).right.val (T.ab.val l)) = (U b).cls y :=
      congrArg Prod.fst (congrArg Prod.snd hs)
    have hz : (U c).cls ((S.bin cd).left.val (T.cd.val l)) = (U c).cls z :=
      congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd hs))
    have hw : (U d).cls ((S.bin cd).right.val (T.cd.val l)) = (U d).cls w :=
      congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd hs))
    let out := (S.bin gh).out.val (T.gh.val l)
    refine ⟨(S.bin ab).out.val (T.ab.val l), (S.bin cd).out.val (T.cd.val l),
      (S.bin ac).out.val (T.ac.val l), (S.bin bd).out.val (T.bd.val l), out, out,
      ⟨T.ab.val l, hx, hy, rfl⟩, ⟨T.cd.val l, hz, hw, rfl⟩,
      ⟨T.ef.val l, congrArg _ (T.row1 l), congrArg _ (T.row2 l), T.whole l⟩,
      ⟨T.ac.val l, ?_, ?_, rfl⟩, ⟨T.bd.val l, ?_, ?_, rfl⟩,
      ⟨T.gh.val l, congrArg _ (T.col1 l), congrArg _ (T.col2 l), rfl⟩,
      (classes (U k).graph).refl _⟩
    · exact (congrArg (U a).cls (T.tl l)).trans hx
    · exact (congrArg (U c).cls (T.bl l)).trans hz
    · exact (congrArg (U b).cls (T.tr l)).trans hy
    · exact (congrArg (U d).cls (T.br l)).trans hw

/-- Strict and uniquely determined component operations, derived directly
from binary, three-term and rectangular Segal diagrams. -/
theorem Data.strict (S : Data U P) :
    ∃ m : Ops (fun b => (U b).π) P,
      Computes (P := P) (X := fun b => (U b).V) (fun b => classes (U b).graph) S.fill m ∧
      Strict (P := P) (Y := fun b => (U b).π) m ∧
      ∀ n : Ops (fun b => (U b).π) P,
        Computes (P := P) (X := fun b => (U b).V) (fun b => classes (U b).graph) S.fill n →
          @n = @m := by
  apply (descent (P := P) (X := fun b => (U b).V) (fun b => classes (U b).graph)
    S.fill (fun p => (S.bin p).total (S.bij p).2)
    (fun p => (S.bin p).unique (S.bij p).1)).mp
  exact S.coherent

/-- Every matched triple and rectangle of selected boundaries admits both
evaluations at the same boundary. Every binary labelling determines the
corresponding product of input components. -/
theorem selected {Z : Type u} {L : Skeleton Z} {sel : Z → Prop}
    {V : Pair L → Space.{v}} (S : Data V (Shape L)) (laws : LowerLaws L)
    (sub : ∀ i a b, L.tgt i a = L.src i b → sel a → sel b → sel (L.join i a b)) :
    ∃ m : Ops (fun a => (V a.val).π) (Restricted L sel),
      Matched (S := L) (sel := sel) (Y := fun a => (V a.val).π) m ∧
      ∀ i (a b : Selected L sel), Match i a.val b.val →
      ∃ (c : Selected L sel) (p : Restricted L sel i a b c),
        (∀ d, Restricted L sel i a b d → d = c) ∧
        ∀ t : (S.bin p).lab.V,
          m p ((V a.val).cls ((S.bin p).left.val t)) ((V b.val).cls ((S.bin p).right.val t)) =
            (V c.val).cls ((S.bin p).out.val t) := by
  obtain ⟨m, matched, computes⟩ := selected_products_total (X := fun b => (V b).V)
    laws (fun b => classes (V b).graph) S.fill
    (fun p => (S.bin p).total (S.bij p).2) (fun p => (S.bin p).unique (S.bij p).1)
    S.coherent sub
  refine ⟨m, matched, ?_⟩
  intro i a b h
  obtain ⟨c, p, eq, calcF⟩ := computes i a b h
  exact ⟨c, p, eq, fun t => calcF _ _ _ ⟨t, rfl, rfl, rfl⟩⟩

/-- A change of boundary labels and maps of the cell graphs. For preserving
products we need compatibility only with the three binary restrictions. -/
structure Comparison {J : Type u} {V : J → Space.{v}} {Q : Fin 4 → J → J → J → Prop}
    (S : Data U P) (T : Data V Q) where
  colour : I → J
  shape : ∀ {i a b c}, P i a b c → Q i (colour a) (colour b) (colour c)
  cell : ∀ a, Face (U a) (V (colour a))
  binary : ∀ {i a b c} (p : P i a b c), Face (S.bin p).lab (T.bin (shape p)).lab
  left : ∀ {i a b c} (p : P i a b c) t,
    (T.bin (shape p)).left.val ((binary p).val t) = (cell a).val ((S.bin p).left.val t)
  right : ∀ {i a b c} (p : P i a b c) t,
    (T.bin (shape p)).right.val ((binary p).val t) = (cell b).val ((S.bin p).right.val t)
  out : ∀ {i a b c} (p : P i a b c) t,
    (T.bin (shape p)).out.val ((binary p).val t) = (cell c).val ((S.bin p).out.val t)

/-- Naturality of the descended operations for a given graph comparison. -/
theorem Comparison.preserves {J : Type u} {V : J → Space.{v}} {Q : Fin 4 → J → J → J → Prop}
    {S : Data U P} {T : Data V Q} (f : Comparison S T)
    {m : Ops (fun b => (U b).π) P} {n : Ops (fun b => (V b).π) Q}
    (hm : Computes (P := P) (X := fun b => (U b).V) (fun b => classes (U b).graph) S.fill m)
    (hn : Computes (P := Q) (X := fun b => (V b).V) (fun b => classes (V b).graph) T.fill n)
    {i a b c} (p : P i a b c) (x : (U a).π) (y : (U b).π) :
    (f.cell c).map (m p x y) = n (f.shape p) ((f.cell a).map x) ((f.cell b).map y) := by
  obtain ⟨t, ht⟩ := (S.bij p).2 (x, y)
  obtain ⟨k, rfl⟩ := Quotient.exists_rep t
  have ha : (U a).cls ((S.bin p).left.val k) = x := congrArg Prod.fst ht
  have hb : (U b).cls ((S.bin p).right.val k) = y := congrArg Prod.snd ht
  subst x y
  have val : m p ((U a).cls ((S.bin p).left.val k)) ((U b).cls ((S.bin p).right.val k)) =
      (U c).cls ((S.bin p).out.val k) := hm p ⟨k, rfl, rfl, rfl⟩
  rw [val]
  exact (hn (f.shape p) ⟨(f.binary p).val k, congrArg _ (f.left p k),
    congrArg _ (f.right p k), f.out p k⟩).symm

end WeakUnits.Segal
