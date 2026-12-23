module
public import WeakUnits.BalancedVertical

@[expose] public section

/-! # Strict associativity and rectangular interchange for balanced comparisons -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Balanced
variable (P : Balanced U V) (Q : Balanced V W)


theorem split_ext {R S : Strip A B} (k : R.cell = S.cell)
    (u : ∀ {s t q}, Face s → G.tgt s = G.src t → Pair e t q →
      R.atPair (s ◇ t) q = S.atPair (s ◇ t) q) : R = S := by
  refine Strip.ext k ?_
  intro s q r
  have p := D.unitAt (G.src s)
  have x := p.lam r.fst (D.srcAt _).symm
  have i := r.first p.face
  have y := S.nat i x r.snd.link
  rw [← k,← u p.face (D.tgtAt _) r] at y
  have t := S.at_link r
  rw [← k] at t
  exact ((R.face.link.h x).v (B.act.face _ r.snd).link).cancel_left
    (R.at_link r) t ((R.nat i x r.snd.link).trans y.symm)

theorem join_unique {R : Strip U.state W.state}
    (b : Pasting P.strip Q.strip R (P.strip.cell ◇ Q.strip.cell)) :
    P.join Q = R := by
  have k : P.strip.cell ◇ Q.strip.cell = R.cell :=
    (P.both_face Q).link.c.symm.trans b.edge.c
  apply split_ext k
  intro s t q h i r
  have l := b.square h i r
  rw [k,((R.at_link (r.first h)).left)] at l
  exact (P.join_split Q h i r).trans l.symm

theorem exchange (P' : Balanced M N) (Q' : Balanced N L) :
    (P.tensor P').seq (Q.tensor Q') = (P.seq Q).tensor (P'.seq Q') := by
  apply ext
  have b := (P.pasted Q).tensor (P'.pasted Q')
  rw [interchange (P.strip.finish.trans Q.strip.start.symm)
    (P'.strip.finish.trans Q'.strip.start.symm)] at b
  exact (P.tensor P').join_unique (Q.tensor Q') b

theorem seq_assoc (R : Balanced W L) :
    (P.seq Q).seq R = P.seq (Q.seq R) := by
  apply ext
  symm
  apply P.join_unique (Q.seq R)
  let Z := (P.seq Q).join R
  have k : P.strip.cell ◇ (Q.seq R).strip.cell = Z.cell :=
    (va P.strip.cell Q.strip.cell R.strip.cell).symm
  have m : P.strip.cell ◇ (Q.seq R).strip.cell ∶
      P.strip.cell ◇ (Q.seq R).strip.cell ⟹ Z.cell := k ▸ (P.both_face (Q.seq R)).link
  apply Strip.by_last m
  intro s t q j hs ht i l r
  have b := (P.pasted Q).first R.strip hs ht i l r
  have v := Z.at_link ((r.first ht).first hs)
  unfold Strip.Fits
  rw [k,v.left,← va s t q,(P.seq Q).join_split R (hs.v ht) ((tv _ _).trans l) r]
  change _ = P.strip.spread (Q.join R) s (t ◇ q) j
  unfold Strip.spread
  rw [Q.join_split R ht l r,va t]
  have h := (P.seq Q).strip.spread_link R.strip (hs.v ht) ((tv _ _).trans l) r
  exact h.left.symm.trans b

end Balanced

end
end WeakUnits.Tiles
