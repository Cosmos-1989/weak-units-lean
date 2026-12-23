module
public import WeakUnits.TileFrameUnits

@[expose] public section

/-! # Recognizing marked cells and equivalences in the frame -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}

namespace Units
variable (L : T.Laws) (I : Units T)

theorem at_point (i : (T.hom p p).Obj) : I.mark (point i) ↔ I.good p i := by
  refine ⟨?_,fun h => ⟨p,i,h,rfl⟩⟩
  rintro ⟨q,t,k,w⟩
  cases w
  exact k

theorem marked : Marked (I.domain L) := by
  constructor
  · rintro _ q f h ⟨p,a,k,rfl⟩
    have d := h.d
    have c := h.c
    cases f with
    | blank => cases d
    | @node s t x y g =>
      cases d
      exact ⟨_,_,I.move g k,c.symm⟩
  rintro _ ⟨_,_,k,rfl⟩
  exact I.multiplication L k

theorem equiv (a : (T.hom p q).Obj) (b : (T.hom q p).Obj)
    (h : I.good p (T.vert.obj a b)) (k : I.good q (T.vert.obj b a)) :
    Equiv (I.domain L) (point a) :=
  ⟨point b,rfl,rfl,rfl,rfl,⟨_,_,h,v_point a⟩,⟨_,_,k,v_point b⟩⟩

theorem tensor_full (i : (T.hom p p).Obj)
    (h : ∀ r s, FullOn ((T.hor (a := r) (b := s)).right i))
    {a b : T.Box} (u : Face (G := grid L) a) (w : Face (G := grid L) b)
    (x : a.src = b.src) (y : a.tgt = b.tgt) :
    Fully (G := grid L) (fun g => g.h (point i)) a b := by
  let F := (T.hor (a := a.src) (b := a.tgt)).right i
  exact fully L (fun g => g.h (point i)) (p := a.src) (q := a.tgt)
    (r := T.prod a.src p) (s := T.prod a.tgt p) F.obj (fun f => f.map F)
    (Box.h_blank _ _ _) (fun t => h_point t i) (fun f => Box.h_node _ _)
    (h _ _).iso u w rfl rfl x.symm y.symm
end Units

end Frame

end
end WeakUnits.Tiles
