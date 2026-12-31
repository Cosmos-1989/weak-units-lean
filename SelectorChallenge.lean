module
public import Std

@[expose] public section

/-! # Strict selectors on positive powers in dimension three -/
namespace WeakUnits.Tiles
noncomputable section

/-- Objects are the one-cells at a fixed object. An arrow in the groupoid
is an invertible three-cell. Its two faces are represented by their
identity three-cells. An extra zero at each boundary allows us to make
the middle operation total. The interchange law with the outer product
only concerns actual composable pairs. -/
structure Grid where
  Obj : Type
  Cell : Type
  tensor : Obj → Obj → Obj
  assoc : ∀ x y z, tensor (tensor x y) z = tensor x (tensor y z)
  src : Cell → Obj
  tgt : Cell → Obj
  d : Cell → Cell
  c : Cell → Cell
  inv : Cell → Cell
  h : Cell → Cell → Cell
  v : Cell → Cell → Cell
  comp : Cell → Cell → Cell
  dd : ∀ f, d (d f) = d f
  dc : ∀ f, d (c f) = c f
  cd : ∀ f, c (d f) = d f
  cc : ∀ f, c (c f) = c f
  sd : ∀ f, src (d f) = src f
  sc : ∀ f, src (c f) = src f
  td : ∀ f, tgt (d f) = tgt f
  tc : ∀ f, tgt (c f) = tgt f
  di : ∀ f, d (inv f) = c f
  ci : ∀ f, c (inv f) = d f
  id_left : ∀ f, comp (d f) f = f
  id_right : ∀ f, comp f (c f) = f
  undo : ∀ f, comp f (inv f) = d f
  redo : ∀ f, comp (inv f) f = c f
  dseq : ∀ {f g}, c f = d g → d (comp f g) = d f
  cseq : ∀ {f g}, c f = d g → c (comp f g) = c g
  seq_assoc : ∀ {f g k}, c f = d g → c g = d k → comp (comp f g) k = comp f (comp g k)
  dh : ∀ f g, d (h f g) = h (d f) (d g)
  ch : ∀ f g, c (h f g) = h (c f) (c g)
  dv : ∀ f g, d (v f g) = v (d f) (d g)
  cv : ∀ f g, c (v f g) = v (c f) (c g)
  sh : ∀ f g, src (h f g) = tensor (src f) (src g)
  th : ∀ f g, tgt (h f g) = tensor (tgt f) (tgt g)
  sv : ∀ f g, src (v f g) = src f
  tv : ∀ f g, tgt (v f g) = tgt g
  h_assoc : ∀ f g k, h (h f g) k = h f (h g k)
  v_assoc : ∀ f g k, v (v f g) k = v f (v g k)
  h_seq : ∀ {f g a b}, c f = d g → c a = d b → h (comp f g) (comp a b) = comp (h f a) (h g b)
  v_seq : ∀ {f g a b}, c f = d g → c a = d b → v (comp f g) (comp a b) = comp (v f a) (v g b)
  interchange : ∀ {f g a b}, tgt f = src g → tgt a = src b → h (v f g) (v a b) = v (h f a) (h g b)

namespace Grid
variable {G : Grid}

/-- The outer product of three-cells. -/
abbrev horizontal (f g : G.Cell) := G.h f g
/-- The middle product of three-cells. -/
abbrev vertical (f g : G.Cell) := G.v f g
/-- Composition of arrows in the groupoid. -/
abbrev seq (f g : G.Cell) := G.comp f g
/-- The tensor product of underlying one-cells. -/
abbrev prod (x y : G.Obj) := G.tensor x y
/-- The groupoid inverse. -/
abbrev rev (f : G.Cell) := G.inv f
end Grid

scoped infixr:80 " ⊠ " => Grid.horizontal
scoped infixr:75 " ◇ " => Grid.vertical
scoped infixr:65 " ≫ " => Grid.seq
scoped infixr:80 " ⊛ " => Grid.prod
scoped postfix:max "⁻" => Grid.rev

variable {G : Grid} {a b c f g : G.Cell}
/-- An identity three-cell representing a two-dimensional face. -/
def Face (f : G.Cell) := G.d f = f

/-- The arrow f has source face a and target face b. -/
structure Link (f a b : G.Cell) : Prop where
  d : G.d f = a
  c : G.c f = b

scoped notation:50 f:51 " ∶ " a:51 " ⟹ " b:51 => Link f a b

/-- Every arrow between the images comes from an arrow between the given faces. -/
def Full (e : G.Cell → G.Cell) (a b : G.Cell) : Prop :=
  ∀ {f}, f ∶ e a ⟹ e b → ∃ g, (g ∶ a ⟹ b) ∧ e g = f

/-- Arrows between the given faces are determined by their images. -/
def Faithful (e : G.Cell → G.Cell) (a b : G.Cell) : Prop :=
  ∀ {f g}, f ∶ a ⟹ b → g ∶ a ⟹ b → e f = e g → f = g

/-- The induced map between these two hom sets is bijective. -/
structure Fully (e : G.Cell → G.Cell) (a b : G.Cell) : Prop where
  onto : Full e a b
  cancel : Faithful e a b

/-- An endomorphism face with fully faithful left and right middle translations. -/
structure Regular (p : G.Cell) : Prop where
  face : Face p
  loop : G.tgt p = G.src p
  left : ∀ {a b}, Face a → Face b → G.src a = G.src p → G.src b = G.src p → G.tgt a = G.tgt b →
    Fully (fun f => p ◇ f) a b
  right : ∀ {a b}, Face a → Face b → G.tgt a = G.src p → G.tgt b = G.src p → G.src a = G.src b →
    Fully (fun f => f ◇ p) a b

/-- A regular face with a reduction from its square. -/
structure UnitData (p m : G.Cell)  : Prop extends Regular p where
  reduce : m ∶ p ◇ p ⟹ p

/-- Marked regular faces closed under tensor, with a marked reducible loop at each object. -/
structure Domain (G : Grid) where
  marked : G.Cell → Prop
  regular : ∀ {p}, marked p → Regular p
  tensor : ∀ {p q}, marked p → marked q → marked (p ⊠ q)
  existsAt : ∀ x, ∃ p m, G.src p = x ∧ marked p ∧ (m ∶ p ◇ p ⟹ p)

/-- The unit predicate is invariant under isomorphisms and is represented
by idempotents up to isomorphism. -/
structure Marked (D : Domain G) : Prop where
  change : ∀ {p q f}, f ∶ p ⟹ q → D.marked p → D.marked q
  mul : ∀ {p}, D.marked p → ∃ m, UnitData p m

/-- Opposite faces with both composites marked. -/
structure Inverse (D : Domain G) (a b : G.Cell) : Prop where
  fwd : Face a
  bwd : Face b
  src : G.src b = G.tgt a
  tgt : G.tgt b = G.src a
  unit : D.marked (a ◇ b)
  counit : D.marked (b ◇ a)

/-- Existence of a two-sided inverse modulo marked faces. -/
def Equiv (D : Domain G) (a : G.Cell) : Prop := ∃ b, Inverse D a b

/-- A marked reducible face and a multiplication at its source. -/
structure Seed (D : Domain G) where
  p : G.Cell
  m : G.Cell
  op : G.Cell
  marked : D.marked p
  unit : UnitData p m
  face : Face op
  source : G.src op = G.src p ⊛ G.src p
  target : G.tgt op = G.src p

/-- A seed with the stated marking, equivalence and cancellation hypotheses for right tensoring. -/
structure Free (D : Domain G) extends Seed D where
  marks : Marked D
  equiv : Equiv D op
  full : ∀ {a b}, Face a → Face b → G.src a = G.src b → G.tgt a = G.tgt b →
    Fully (fun f => f ⊠ p) a b
  onto : ∀ (x y : G.Obj) {t}, Face t → G.src t = x ⊛ G.src p → G.tgt t = y ⊛ G.src p →
    ∃ a, Face a ∧ G.src a = x ∧ G.tgt a = y ∧ ∃ f, f ∶ a ⊠ p ⟹ t

variable {D : Domain G}

/-- A strictly associative double system indexed by positive powers.
Index i denotes length i+1. Each pair of words has a chosen generator.
All parallel faces have a distinguished comparison, and these comparisons
respect each product. Vertical loops map to marked faces. -/
structure PowerSelector (D : Domain G) (e : G.Obj) where
  word : Nat → G.Obj
  start : word 0 = e
  prod : ∀ i j, word (i+j+1) = word i ⊛ word j
  S : Nat → Nat → Type
  gen : ∀ i j, S i j
  v : ∀ {i j k}, S i j → S j k → S i k
  h : ∀ {i j k l}, S i j → S k l → S (i+k+1) (j+l+1)
  va : ∀ {i j k l} (a : S i j) (b : S j k) (c : S k l), v (v a b) c = v a (v b c)
  ha : ∀ {i j k l r s} (a : S i j) (b : S k l) (c : S r s), HEq (h (h a b) c) (h a (h b c))
  exchange : ∀ {i j k l r s} (a : S i j) (b : S j k) (c : S l r) (d : S r s),
    h (v a b) (v c d) = v (h a c) (h b d)
  val : ∀ {i j}, S i j → G.Cell
  face : ∀ {i j} (a : S i j), Face (val a)
  src : ∀ {i j} (a : S i j), G.src (val a) = word i
  tgt : ∀ {i j} (a : S i j), G.tgt (val a) = word j
  loop : ∀ {i} (a : S i i), D.marked (val a)
  vert : ∀ {i j k} (a : S i j) (b : S j k), val (v a b) = val a ◇ val b
  hor : ∀ {i j k l} (a : S i j) (b : S k l), val (h a b) = val a ⊠ val b
  top : ∀ {i j}, S i j → S i j → G.Cell
  link : ∀ {i j} (a b : S i j), top a b ∶ val a ⟹ val b
  one : ∀ {i j} (a : S i j), top a a = val a
  mul : ∀ {i j} (a b c : S i j), top a b ≫ top b c = top a c
  top_v : ∀ {i j k} (a b : S i j) (c d : S j k), top a b ◇ top c d = top (v a c) (v b d)
  top_h : ∀ {i j k l} (a b : S i j) (c d : S k l), top a b ⊠ top c d = top (h a c) (h b d)

/-- A cancellable marked generator with a weakly invertible reduction
of its square admits a strict system on all positive powers. -/
theorem power_selector (E : Free D) : Nonempty (PowerSelector D (G.src E.p)) := by sorry

end
end WeakUnits.Tiles
