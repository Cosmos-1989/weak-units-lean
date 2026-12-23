module
public import WeakUnits.MatchingStrips

@[expose] public section

/-! # Propagation of agreement across two consecutive comparisons -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Match
variable {P P' : Strip A B} {Q Q' : Strip B C} {R R' : Strip A C}

theorem spread_iff (p : f ∶ P.cell ⟹ P'.cell) (z : g ∶ Q.cell ⟹ Q'.cell)
    (hs : Face s) (i : G.tgt s = G.src t) (r : Pair e t q) (d : Agrees Q Q' g t q) :
    ((f ◇ g) ⊠ (s ◇ t) ◇ C.F q ≫ P'.spread Q' s t q = P.spread Q s t q) ↔
      Agrees P P' f s (t ◇ q) := by
  have x := r.last hs i
  have b := p.h hs.link
  have v := (z.h r.fst.link).v (C.act.face _ r.snd).link
  have l := Q'.at_link r
  have k := Q.at_link r
  have e₀ := b.dom.link.v k
  have e₁ := b.v k.cod.link
  have j := P'.at_link x
  have a := p.finish.trans (P.finish.trans (Q.start.symm.trans z.start.symm))
  unfold Agrees at *
  unfold Strip.spread
  rw [interchange a i,va,← (b.v v).assoc (b.cod.link.v l) j,
    ← b.v_seq b.cod.link v l,b.right,d]
  have u : f ⊠ s ◇ Q.atPair t q = P.cell ⊠ s ◇ Q.atPair t q ≫ f ⊠ s ◇ B.F (t ◇ q) := by
    rw [← b.dom.link.v_seq b k k.cod.link,b.left,k.right]
  rw [u,e₀.assoc e₁ j]
  exact ⟨fun h => e₀.cancel_left (e₁.seq j) (P.at_link x) h,fun h => by rw [h]⟩

theorem paste_iff (u : Pasting P Q R m) (v : Pasting P' Q' R' n)
    (p : f ∶ P.cell ⟹ P'.cell) (z : g ∶ Q.cell ⟹ Q'.cell) (l : k ∶ R.cell ⟹ R'.cell)
    (sq : m ≫ k = (f ◇ g) ≫ n)
    (hs : Face s) (i : G.tgt s = G.src t) (r : Pair e t q) (d : Agrees Q Q' g t q) :
    Agrees R R' k (s ◇ t) q ↔ Agrees P P' f s (t ◇ q) := by
  have h := r.first hs
  have w := C.act.face _ h.snd
  have j := h.fst
  have a := (u.edge.h j.link).v w.link
  have b := (l.h j.link).v w.link
  have x := ((p.v z).h j.link).v w.link
  have y := (v.edge.h j.link).v w.link
  have e₀ : m ⊠ (s ◇ t) ◇ C.F q ≫ k ⊠ (s ◇ t) ◇ C.F q =
      (f ◇ g) ⊠ (s ◇ t) ◇ C.F q ≫ n ⊠ (s ◇ t) ◇ C.F q := by
    rw [← w.right_v (u.edge.h j.link) (l.h j.link),
      ← w.right_v ((p.v z).h j.link) (v.edge.h j.link),
      ← j.right_h u.edge l,← j.right_h (p.v z) v.edge,sq]
  have su : m ⊠ (s ◇ t) ◇ C.F q ≫ R.atPair (s ◇ t) q = P.spread Q s t q := u.square hs i r
  have sv' : n ⊠ (s ◇ t) ◇ C.F q ≫ R'.atPair (s ◇ t) q = P'.spread Q' s t q := v.square hs i r
  rw [← spread_iff p z hs i r d,← su,← sv',← x.assoc y (R'.at_link h),← e₀,
    a.assoc b (R'.at_link h)]
  exact ⟨fun k => congrArg (fun value => m ⊠ (s ◇ t) ◇ C.F q ≫ value) k,
    a.cancel_left (b.seq (R'.at_link h)) (R.at_link h)⟩

end Match

end
end WeakUnits.Tiles
