module
public import WeakUnits.TileFrameLaws
public import WeakUnits.TileActionChoice

@[expose] public section

/-! # The groupoid model of a strict frame -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}


def grid (L : Laws T) : Grid where
  Obj := T.Obj
  Cell := T.Box
  tensor := T.prod
  assoc := T.assoc
  src := Box.src
  tgt := Box.tgt
  d := Box.d
  c := Box.cod
  inv := Box.inv
  h := Box.h
  v := Box.v
  comp := Box.mul
  dd := by intro f; cases f <;> rfl
  dc := by intro f; cases f <;> rfl
  cd := by intro f; cases f <;> rfl
  cc := by intro f; cases f <;> rfl
  sd := Box.src_d
  sc := Box.src_c
  td := Box.tgt_d
  tc := Box.tgt_c
  di := by intro f; cases f <;> rfl
  ci := by intro f; cases f <;> rfl
  id_left := Box.left
  id_right := Box.right
  undo := Box.undo
  redo := Box.redo
  dseq := Box.mul_dom
  cseq := Box.mul_cod
  seq_assoc := Box.assoc
  dh f g := (Box.lower_h f g).1
  ch f g := (Box.lower_h f g).2
  dv f g := (Box.lower_v f g).1
  cv f g := (Box.lower_v f g).2
  sh := Box.src_h
  th := Box.tgt_h
  sv := Box.src_v
  tv := Box.tgt_v
  h_assoc := L.horizontal
  v_assoc := L.vertical
  h_seq := Box.h_mul
  v_seq := Box.v_mul
  interchange := L.square

variable (L : Laws T)

theorem v_point {l : (T.hom q r).Obj} (a : (T.hom p q).Obj) :
    (point a).v (point l) = point (T.vert.obj a l) := by
  rw [point,point,Box.v_node,Bifunctor.iso_id]

theorem h_point (a : (T.hom p q).Obj) (b : (T.hom r s).Obj) :
    (point a).h (point b) = point (T.hor.obj a b) := by
  rw [point,point,Box.h_node,Bifunctor.iso_id]

theorem root (x : T.Box) (h : Face (G := grid L) x) :
    (∃ p q, x = Box.blank p q) ∨
    (∃ p q, ∃ a : (T.hom p q).Obj, x = point a) := by
  cases x with
  | blank p q => exact .inl ⟨_,_,rfl⟩
  | @node p q a b f => exact .inr ⟨p,q,a,h.symm⟩

theorem actual {x : T.Box} (h : Link (G := grid L) x (point a) (point b)) :
    ∃ f : Iso (T.hom p q) a b, x = .node f := by
  obtain ⟨r,s⟩ := h
  cases x <;> cases r <;> cases s
  exact ⟨_,rfl⟩

theorem at_blank {x : T.Box} (h : Link (G := grid L) x (.blank p q) (.blank p q)) :
    x = .blank p q := by
  have k := h.d
  cases x <;> cases k
  rfl

end Frame

end
end WeakUnits.Tiles
