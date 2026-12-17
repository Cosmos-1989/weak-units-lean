module
public import WeakUnits.Fibres

@[expose] public section

/-!
# The graph of the comparison on four-cells (Proposition 12.3)

The index in B includes the prescribed boundary in the middle three-skeleton.
X and Y are the fibres at its two projections. L and R are the two component
sets of the target. The two endpoint labels and transport along a boundary
path give the three known sides of the comparison square.

For a binary shape, transport between diagrams must commute with all three
restrictions. We use injectivity of the two input restrictions together on
components in the target. No compatibility of a dashed bijection with
composition is part of the input. The argument does not construct the lower
skeleton, path lifting, or the Segal equivalence in Lemma 12.2.
-/

namespace WeakUnits.Span
open WeakUnits.Fibres
universe u v w s t r

variable {B : Type u} {X : B → Type v} {Y : B → Type w}
  {L : B → Type s} {R : B → Type t} {P : Fin 4 → B → B → B → Prop}

structure Square (X : B → Type v) (Y : B → Type w) (L : B → Type s) (R : B → Type t) where
  left : ∀ a, X a → L a
  right : ∀ a, Y a → R a
  move : ∀ a, L a → R a
  left_inj : ∀ a, Function.Injective (left a)
  left_onto : ∀ a, Function.Surjective (left a)
  right_inj : ∀ a, Function.Injective (right a)
  right_onto : ∀ a, Function.Surjective (right a)
  move_inj : ∀ a, Function.Injective (move a)
  move_onto : ∀ a, Function.Surjective (move a)

namespace Square
variable (D : Square X Y L R)

/-- The middle fibre is the graph over one specified lower boundary. -/
def Graph (a : B) :=
  {p : X a × Y a // D.move a (D.left a p.1) = D.right a p.2}

def fst {a} (z : D.Graph a) : X a := z.val.1
def snd {a} (z : D.Graph a) : Y a := z.val.2

theorem projections (a : B) :
    (Function.Injective (D.fst (a := a)) ∧ Function.Surjective (D.fst (a := a))) ∧
    (Function.Injective (D.snd (a := a)) ∧ Function.Surjective (D.snd (a := a))) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro z w e
    exact Subtype.ext (Prod.ext e (D.right_inj a
      (z.property.symm.trans ((congrArg (fun x => D.move a (D.left a x)) e).trans w.property))))
  · intro x
    obtain ⟨y,h⟩ := D.right_onto a (D.move a (D.left a x))
    exact ⟨⟨(x,y),h.symm⟩,rfl⟩
  · intro z w e
    exact Subtype.ext (Prod.ext (D.left_inj a (D.move_inj a
      (z.property.trans ((congrArg (D.right a) e).trans w.property.symm)))) e)
  · intro y
    obtain ⟨l,h⟩ := D.move_onto a (D.right a y)
    obtain ⟨x,k⟩ := D.left_onto a l
    exact ⟨⟨(x,y),(congrArg (D.move a) k).trans h⟩,rfl⟩

/-- The missing edge exists, is bijective, and is forced by the three
given edges even for empty fibres. -/
theorem dashed (a : B) : ∃ f : X a → Y a,
    (∀ x, D.move a (D.left a x) = D.right a (f x)) ∧
    Function.Injective f ∧ Function.Surjective f ∧
    ∀ g : X a → Y a, (∀ x, D.move a (D.left a x) = D.right a (g x)) → g = f := by
  let f x := Classical.choose (D.right_onto a (D.move a (D.left a x)))
  have H (x) : D.move a (D.left a x) = D.right a (f x) :=
    (Classical.choose_spec (D.right_onto a (D.move a (D.left a x)))).symm
  refine ⟨f,H,?_,?_,?_⟩
  · intro x y e
    exact D.left_inj a (D.move_inj a
      ((H x).trans ((congrArg (D.right a) e).trans (H y).symm)))
  · intro y
    obtain ⟨z,rfl⟩ := (D.projections a).2.2 y
    exact ⟨D.fst z,D.right_inj a ((H _).symm.trans z.property)⟩
  · intro g hg
    exact funext fun x => D.right_inj a ((hg x).symm.trans (H x))

/-- Three restrictions of components of binary diagrams. The shape is
typed over the entire lower labelling, including the composite boundary. -/
structure Faces (L : B → Type s) (a b c : B) where
  shape : Type r
  first : shape → L a
  second : shape → L b
  out : shape → L c

/-- Transport on a binary diagram commutes with restriction. Only the
target requires uniqueness of a diagram component from its two inputs. -/
structure Binary {a b c} (m : X a → X b → X c) (n : Y a → Y b → Y c) where
  source : Faces.{u,s,r} L a b c
  target : Faces.{u,t,r} R a b c
  transport : source.shape → target.shape
  first : ∀ z, target.first (transport z) = D.move a (source.first z)
  second : ∀ z, target.second (transport z) = D.move b (source.second z)
  out : ∀ z, target.out (transport z) = D.move c (source.out z)
  separate : ∀ z w, target.first z = target.first w →
    target.second z = target.second w → z = w
  labelLeft : ∀ x y, ∃ z, source.first z = D.left a x ∧
    source.second z = D.left b y ∧ source.out z = D.left c (m x y)
  labelRight : ∀ x y, ∃ z, target.first z = D.right a x ∧
    target.second z = D.right b y ∧ target.out z = D.right c (n x y)

theorem closed {a b c} {m : X a → X b → X c} {n : Y a → Y b → Y c}
    (T : D.Binary m n) (x : D.Graph a) (y : D.Graph b) :
    D.move c (D.left c (m (D.fst x) (D.fst y))) = D.right c (n (D.snd x) (D.snd y)) := by
  obtain ⟨z,h,k,l⟩ := T.labelLeft (D.fst x) (D.fst y)
  obtain ⟨w,h',k',l'⟩ := T.labelRight (D.snd x) (D.snd y)
  have e : T.transport z = w := T.separate _ _
    (by rw [T.first,h,h']; exact x.property)
    (by rw [T.second,k,k']; exact y.property)
  rw [← l, ← T.out, e, l']

/-- Existence and uniqueness of an operation making both projections
strict. Both strict laws transfer through the injective projection,
so no separate strictness assumption on Y is needed. -/
theorem strict_span (m : Ops X P) (n : Ops Y P) (hm : Strict (P := P) (Y := X) m)
    (binary : ∀ {i a b c} (p : P i a b c), Nonempty (D.Binary (m p) (n p))) :
    ∃ k : Ops D.Graph P, Strict (P := P) (Y := D.Graph) k ∧
      (∀ {i a b c} (p : P i a b c) (x : D.Graph a) (y : D.Graph b),
        D.fst (k p x y) = m p (D.fst x) (D.fst y) ∧
        D.snd (k p x y) = n p (D.snd x) (D.snd y)) ∧
      ∀ j : Ops D.Graph P, (∀ {i a b c} (p : P i a b c) (x : D.Graph a) (y : D.Graph b),
        D.fst (j p x y) = m p (D.fst x) (D.fst y)) → @j = @k := by
  let k : Ops D.Graph P := fun p x y =>
    ⟨(m p (D.fst x) (D.fst y), n p (D.snd x) (D.snd y)),
      D.closed (Classical.choice (binary p)) x y⟩
  refine ⟨k,⟨?_,?_⟩,?_,?_⟩
  · intro i a b c d e f ab dc bc ae x y z
    exact (D.projections f).1.1 (hm.1 ab dc bc ae (D.fst x) (D.fst y) (D.fst z))
  · intro i j a b c d e f g h l ij ab cd ef ac bd gh x y z w
    exact (D.projections l).1.1
      (hm.2 ij ab cd ef ac bd gh (D.fst x) (D.fst y) (D.fst z) (D.fst w))
  · intros; exact ⟨rfl,rfl⟩
  · intro j hj
    funext i a b c p x y
    exact (D.projections c).1.1 (hj p x y)

variable {B' : Type u} {X' : B' → Type v} {Y' : B' → Type w}
  {L' : B' → Type s} {R' : B' → Type t} {P' : Fin 4 → B' → B' → B' → Prop}
  (D' : Square X' Y' L' R')

/-- A transition in the indexing category acts on the prescribed boundary,
both fibres and their two sets of labels. -/
structure Change where
  base : B → B'
  onX : ∀ a, X a → X' (base a)
  onY : ∀ a, Y a → Y' (base a)
  onL : ∀ a, L a → L' (base a)
  onR : ∀ a, R a → R' (base a)
  left : ∀ a x, D'.left (base a) (onX a x) = onL a (D.left a x)
  right : ∀ a y, D'.right (base a) (onY a y) = onR a (D.right a y)
  move : ∀ a l, D'.move (base a) (onL a l) = onR a (D.move a l)

variable {D D'}

/-- The induced map on the span commutes with both projections by
construction. No choice of inverse to a comparison occurs here. -/
def Change.map (T : D.Change D') {a} (z : D.Graph a) : D'.Graph (T.base a) :=
  ⟨(T.onX a (D.fst z), T.onY a (D.snd z)), by
    change D'.move _ (D'.left _ (T.onX a (D.fst z))) = D'.right _ (T.onY a (D.snd z))
    rw [T.left, T.right, T.move]
    exact congrArg (T.onR a) z.property⟩

theorem Change.unique (T : D.Change D') {a} (f : D.Graph a → D'.Graph (T.base a))
    (hf : ∀ z, D'.fst (f z) = T.onX a (D.fst z)) : f = T.map :=
  funext fun z => (D'.projections _).1.1 (hf z)

/-- Preservation of composition on one side suffices to prove it in
the middle. The two operation families can live on different boundaries. -/
theorem Change.preserves (T : D.Change D')
    (m : Ops X P) (m' : Ops X' P') (k : Ops D.Graph P) (k' : Ops D'.Graph P')
    (h : ∀ {i a b c} (p : P i a b c) (x : D.Graph a) (y : D.Graph b),
      D.fst (k p x y) = m p (D.fst x) (D.fst y))
    (h' : ∀ {i a b c} (p : P' i a b c) (x : D'.Graph a) (y : D'.Graph b),
      D'.fst (k' p x y) = m' p (D'.fst x) (D'.fst y))
    {i a b c} (p : P i a b c) (q : P' i (T.base a) (T.base b) (T.base c))
    (pres : ∀ x y, T.onX c (m p x y) = m' q (T.onX a x) (T.onX b y))
    (x : D.Graph a) (y : D.Graph b) :
    T.map (k p x y) = k' q (T.map x) (T.map y) := by
  apply (D'.projections _).1.1
  rw [h']
  exact (congrArg (T.onX c) (h p x y)).trans (pres _ _)

end Square

/-- Below the top degree the two label maps need only hit every
component. If membership in the transported component can be realized by
a path with specified endpoints, the generator triples cover both sides.
The boundary has been fixed before specifying X, Y and the path family. -/
theorem generator_coverage {X : Type v} {Y : Type w} {L : Type s} {R : Type t}
    (left : X → L) (right : Y → R) (move : L → R) (Path : X → Y → Type r)
    (hl : Function.Surjective left) (hr : Function.Surjective right)
    (hm : Function.Surjective move)
    (lift : ∀ x y, move (left x) = right y → Nonempty (Path x y)) :
    Function.Surjective (fun z : (Σ x, Σ y, Path x y) => z.1) ∧
    Function.Surjective (fun z : (Σ x, Σ y, Path x y) => z.2.1) := by
  constructor
  · intro x
    obtain ⟨y,e⟩ := hr (move (left x))
    obtain ⟨p⟩ := lift x y e.symm
    exact ⟨⟨x,y,p⟩,rfl⟩
  · intro y
    obtain ⟨x,e⟩ := (hm.comp hl) (right y)
    obtain ⟨p⟩ := lift x y e
    exact ⟨⟨x,y,p⟩,rfl⟩

end WeakUnits.Span
