module
public import Std

@[expose] public section

/-! # A calculus of invertible top cells with two lower products -/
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

abbrev horizontal (f g : G.Cell) := G.h f g
abbrev vertical (f g : G.Cell) := G.v f g
abbrev seq (f g : G.Cell) := G.comp f g
abbrev prod (x y : G.Obj) := G.tensor x y
abbrev rev (f : G.Cell) := G.inv f
end Grid

scoped infixr:80 " ⊠ " => Grid.horizontal
scoped infixr:75 " ◇ " => Grid.vertical
scoped infixr:65 " ≫ " => Grid.seq
scoped infixr:80 " ⊛ " => Grid.prod
scoped postfix:max "⁻" => Grid.rev

variable {G : Grid} {a b c f g : G.Cell}
def Face (f : G.Cell) := G.d f = f

structure Link (f a b : G.Cell) : Prop where
  d : G.d f = a
  c : G.c f = b

scoped notation:50 f:51 " ∶ " a:51 " ⟹ " b:51 => Link f a b

theorem Face.cod (p : Face f) : G.c f = f := (congrArg G.c p).symm.trans ((G.cd f).trans p)
theorem Face.link (p : Face f) : f ∶ f ⟹ f := ⟨p,p.cod⟩
theorem Face.h (p : Face f) (q : Face g) : Face (f ⊠ g) := by
  unfold Face at *
  rw [G.dh,p,q]
theorem Face.v (p : Face f) (q : Face g) : Face (f ◇ g) := by
  unfold Face at *
  rw [G.dv,p,q]

theorem Link.seq (p : f ∶ a ⟹ b) (q : g ∶ b ⟹ c) : f ≫ g ∶ a ⟹ c :=
  ⟨(G.dseq (p.c.trans q.d.symm)).trans p.d,(G.cseq (p.c.trans q.d.symm)).trans q.c⟩

end
end WeakUnits.Tiles
