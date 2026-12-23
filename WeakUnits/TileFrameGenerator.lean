module
public import WeakUnits.TileFrameMarks

@[expose] public section

/-! # From ordinary hom equivalences to a generator of coherent powers -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}

structure Generator (I : Units T) (e : T.Obj) where
  unit : (T.hom e e).Obj
  good : I.good e unit
  op : (T.hom (T.prod e e) e).Obj
  back : (T.hom e (T.prod e e)).Obj
  left : I.good _ (T.vert.obj op back)
  right : I.good _ (T.vert.obj back op)
  full : ∀ r s, FullOn ((T.hor (a := r) (b := s)).right unit)
  onto : ∀ r s (t : (T.hom (T.prod r e) (T.prod s e)).Obj), ∃ a : (T.hom r s).Obj,
    Nonempty (Iso _ (T.hor.obj a unit) t)

namespace Generator
variable (L : T.Laws) {I : Units T} {e : T.Obj} (E : Generator I e)

theorem onto_box (x y : T.Obj) {t : T.Box} (h : Face (G := grid L) t)
    (u : t.src = T.prod x e) (v : t.tgt = T.prod y e) :
    ∃ a : T.Box, Face (G := grid L) a ∧ a.src = x ∧ a.tgt = y ∧
      ∃ f, Link (G := grid L) f (a.h (point E.unit)) t := by
  obtain rfl | ⟨t,rfl⟩ := face_cases L h u v
  · exact ⟨.blank x y,rfl,rfl,rfl,.blank _ _,rfl,rfl⟩
  obtain ⟨a,⟨f⟩⟩ := E.onto x y t
  refine ⟨point a,rfl,rfl,rfl,.node f,?_⟩
  rw [h_point]
  exact ⟨rfl,rfl⟩

def free : Free (I.domain L) where
  p := point E.unit
  m := (I.multiplication L E.good).choose
  op := point E.op
  marked := ⟨e,E.unit,E.good,rfl⟩
  unit := (I.multiplication L E.good).choose_spec
  face := rfl
  source := rfl
  target := rfl
  marks := I.marked L
  equiv := I.equiv L E.op E.back E.left E.right
  full := Units.tensor_full L E.unit E.full
  onto x y := E.onto_box L x y
end Generator

end Frame

end
end WeakUnits.Tiles
