module
public import WeakUnits.TileJoinNaturality

@[expose] public section

/-! # Detecting a pasting law after one extra split -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

namespace Strip

def Fits (P : Strip A B) (Q : Strip B C) (R : Strip A C) (m s t q : G.Cell) :=
  m ⊠ (s ◇ t) ◇ C.F q ≫ R.atPair (s ◇ t) q = P.spread Q s t q

variable {P : Strip A B} {Q : Strip B C} {R : Strip A C}
  (z : m ∶ P.cell ◇ Q.cell ⟹ R.cell)
include z

theorem move (r : Pair e s t) (k : f ∶ s ⟹ a) :
    (P.cell ◇ Q.cell) ⊠ f ◇ C.F t ≫ m ⊠ a ◇ C.F t ≫ R.atPair a t =
      m ⊠ s ◇ C.F t ≫ R.atPair s t ≫ A.F (f ◇ t) := by
  have d := r.byIso k r.snd.link
  have u := C.act.face _ r.snd
  have h : (P.cell ◇ Q.cell) ⊠ f ≫ m ⊠ a = m ⊠ s ≫ R.cell ⊠ f := (z.h_slide k).symm
  rw [← (z.dom.link.h k |>.v u.link).assoc ((z.h d.fst.link).v u.link) (R.at_link d),
    ← u.right_v (z.dom.link.h k) (z.h d.fst.link),h,u.right_v (z.h r.fst.link) (R.face.link.h k),
    ((z.h r.fst.link).v u.link).assoc ((R.face.link.h k).v u.link) (R.at_link d),R.nat r k r.snd.link]

theorem Fits.transport (h : Face s) (i : G.tgt s = G.src t) (r : Pair e t q)
    (l : f ∶ s ⟹ a) (k : g ∶ t ⟹ b) (v : P.Fits Q R m s t q) :
    P.Fits Q R m a b q := by
  have y := r.byIso k r.snd.link
  have u := C.act.face _ r.snd
  have x := r.first h
  have p := l.v k
  have w := (z.dom.link.h p).v u.link
  have j := R.at_link x
  have o := A.act.map (p.v r.snd.link)
  apply w.cancel_left (((z.h p.cod.link).v u.link).seq (R.at_link (y.first l.cod)))
    (P.spread_link Q l.cod (l.tgt.trans (i.trans k.src.symm)) y)
  unfold Fits at v
  rw [move z x p,← ((z.h p.dom.link).v u.link).assoc j o,v,
    P.spread_nat Q h i r l k r.snd.link]

theorem by_first (e₁ : ∀ {a b t q}, Face a → Face b → G.tgt a = G.src b →
    G.tgt b = G.src t → Pair e t q → P.Fits Q R m (a ◇ b) t q) : Pasting P Q R m := by
  refine ⟨z,?_⟩
  intro s t q h i r
  have u := D.unitAt (G.src s)
  exact Fits.transport z (u.face.v h) ((tv _ _).trans i) r
    (u.lam h (D.srcAt _).symm) r.fst.link (e₁ u.face h (D.tgtAt _) i r)

theorem by_last (e₁ : ∀ {a b t q}, Face a → Face b → G.tgt a = G.src b →
    G.tgt b = G.src t → Pair e t q → P.Fits Q R m a (b ◇ t) q) : Pasting P Q R m := by
  refine ⟨z,?_⟩
  intro s t q h i r
  have u := D.unitAt (G.src t)
  have k := i.trans (D.srcAt _).symm
  exact Fits.transport z h (k.trans (sv _ _).symm) (r.first u.face)
    h.link (u.lam r.fst (D.srcAt _).symm) (e₁ h u.face k (D.tgtAt _) r)

end Strip

end
end WeakUnits.Tiles
