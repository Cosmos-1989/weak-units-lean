module
public import WeakUnits.TileSpread

@[expose] public section

/-! # The two orders of evaluating three consecutive comparisons -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

namespace Pasting
variable {P : Strip A B} {Q : Strip B C} {R : Strip A C}
    {P' : Strip X Y} {Q' : Strip Y Z} {R' : Strip X Z}
    (p : Pasting P Q R m)
include p

theorem first (S : Strip C X) (hs : Face s) (ht : Face t)
    (i : G.tgt s = G.src t) (k : G.tgt t = G.src q) (r : Pair e q j) :
    (m ◇ S.cell) ⊠ ((s ◇ t) ◇ q) ◇ X.F j ≫ R.spread S (s ◇ t) q j =
      P.cell ⊠ s ◇ Q.spread S t q j ≫ P.atPair s (t ◇ q ◇ j) := by
  have y := r.last ht k
  have z := y.last hs i
  have b := y.first hs
  have d := p.edge.h (hs.v ht).link
  have u := S.at_link r
  have v := (P.face.h hs).link
  have l := (Q.face.h ht).link.v u
  have o := Q.at_link y
  have t₁ := d.v u.dom.link
  have t₂ := d.cod.link.v u
  have t₃ := d.dom.link.v u
  have t₄ := d.v u.cod.link
  have a : G.tgt m = G.src S.cell := by rw [p.edge.finish,tv,Q.finish,S.start]
  unfold Strip.spread
  rw [interchange a ((tv s t).trans k),va,
    ← t₁.assoc t₂ (R.at_link b),d.v_slide u,t₃.assoc t₄ (R.at_link b),
    p.square hs i y,interchange (P.finish.trans Q.start.symm) i,va,
    (P.face.h hs).left_v l o,(v.v l).assoc (v.v o) (P.at_link z)]

theorem last (S : Strip X A) (hs : Face s) (ht : Face t)
    (i : G.tgt s = G.src t) (k : G.tgt t = G.src q) (r : Pair e q j) :
    (S.cell ◇ m) ⊠ (s ◇ t ◇ q) ◇ C.F j ≫ S.spread R s (t ◇ q) j =
      S.cell ⊠ s ◇ P.spread Q t q j ≫ S.atPair s (t ◇ q ◇ j) := by
  have y := r.first ht
  have v := S.face.h hs
  have w := (p.edge.h (ht.v r.fst).link).v (C.act.face _ r.snd).link
  have x := S.at_link (y.last hs (i.trans (sv _ _).symm))
  have l : G.tgt S.cell = G.src m := by rw [p.edge.start,sv,P.start,S.finish]
  unfold Strip.spread
  rw [interchange l (i.trans (sv t q).symm),va,
    ← (v.link.v w).assoc (v.link.v (R.at_link y)) x,
    ← v.left_v w (R.at_link y),p.square ht k r,va t]

end Pasting

end
end WeakUnits.Tiles
