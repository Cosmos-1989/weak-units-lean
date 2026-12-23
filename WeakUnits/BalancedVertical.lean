module
public import WeakUnits.SplitPasting

@[expose] public section

/-! # Balanced comparisons are closed under vertical composition -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Balanced
variable (P : Balanced U V) (Q : Balanced V W)


def join : Strip U.state W.state where
  cell := P.both Q
  θ := P.glue Q
  face := P.both_face Q
  start := (sv _ _).trans P.strip.start
  finish := (tv _ _).trans Q.strip.finish
  link := P.glue_link Q
  natural := P.glue_natural Q

theorem join_split (hs : Face s) (h : G.tgt s = G.src t) (r : Pair e t q) :
    (P.join Q).atPair (s ◇ t) q = P.strip.spread Q.strip s t q :=
  P.glue_split Q hs h r

theorem pasted : Pasting P.strip Q.strip (P.join Q) (P.strip.cell ◇ Q.strip.cell) := by
  refine ⟨(P.both_face Q).link,?_⟩
  intro s t q hs i r
  exact ((P.join Q).at_link (r.first hs)).left.trans (P.join_split Q hs i r)

theorem before :
    Pasting U.I (P.join Q) (P.join Q) (left U.state.p U.state.m (P.join Q).cell) := by
  change Pasting U.I (P.join Q) (P.join Q) (left U.state.p U.state.m (P.strip.cell ◇ Q.strip.cell))
  rw [U.state.unit.lam_mul P.strip.face Q.strip.face P.strip.start]
  have l := P.pre.edge.v Q.strip.face.link
  rw [va] at l
  apply Strip.by_last (P := U.I) (Q := P.join Q) (R := P.join Q) l
  intro s t q j hs ht i k r
  have a := P.pre.first Q.strip hs ht i k r
  unfold Strip.Fits
  rw [← va s t q,P.join_split Q (hs.v ht) ((tv _ _).trans k) r]
  unfold Strip.spread
  rw [P.join_split Q ht k r,va t]
  exact a

theorem after :
    Pasting (P.join Q) W.I (P.join Q) (right W.state.p W.state.m (P.join Q).cell) := by
  change Pasting (P.join Q) W.I (P.join Q) (right W.state.p W.state.m (P.strip.cell ◇ Q.strip.cell))
  rw [W.state.unit.rho_mul P.strip.face Q.strip.face Q.strip.finish]
  have l := P.strip.face.link.v Q.post.edge
  rw [← va] at l
  apply Strip.by_first (P := P.join Q) (Q := W.I) (R := P.join Q) l
  intro s t q j hs ht i k r
  have a := Q.post.last P.strip hs ht i k r
  unfold Strip.Fits
  rw [va s t q,P.join_split Q hs (i.trans (sv t q).symm) (r.first ht)]
  unfold Strip.spread
  rw [P.join_split Q hs i (r.last ht k)]
  have c := ((P.strip.face.h hs).link.v
    ((Q.strip.face.h ht).link.v (W.I.at_link r)))
  have cell : (P.join Q).cell = P.strip.cell ◇ Q.strip.cell := rfl
  rw [cell,interchange (P.strip.finish.trans Q.strip.start.symm) i,va (P.strip.cell ⊠ s)]
  unfold Strip.spread at a
  rw [(P.strip.face.h hs).left_v ((Q.strip.face.h ht).link.v (W.I.at_link r))
    (Q.strip.at_link (r.last ht k)), c.assoc
      ((P.strip.face.h hs).link.v (Q.strip.at_link (r.last ht k)))
      (P.strip.at_link ((r.last ht k).last hs i))] at a
  exact a

def seq : Balanced U W := ⟨P.join Q,P.before Q,P.after Q⟩

end Balanced

end
end WeakUnits.Tiles
