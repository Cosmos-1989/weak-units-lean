module
public import WeakUnits.TileThreeSteps

@[expose] public section

/-! # A three-step comparison is independent of the position of the split -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

variable {U V W M N L : Power D e}

namespace Balanced
variable (P : Balanced U V) (Q : Balanced V W)

theorem shift (hs : Face s) (ht : Face t) (i : G.tgt s = G.src t)
    (k : G.tgt t = G.src q) (r : Pair e q j) :
    P.strip.spread Q.strip (s ◇ t) q j = P.strip.spread Q.strip s (t ◇ q) j := by
  have a := P.post.first Q.strip hs ht i k r
  have b := Q.pre.last P.strip hs ht i k r
  have v := V.state.unit.triangle P.strip.face Q.strip.face P.strip.finish Q.strip.start
  have p := P.strip.spread_link Q.strip (hs.v ht) ((tv s t).trans k) r
  have l := P.strip.spread_link Q.strip hs (i.trans (sv t q).symm) (r.first ht)
  have u := ((P.post.edge.v Q.strip.face.link).h ((hs.v ht).v r.fst).link).v
    (W.state.act.face _ r.snd).link
  rw [v,va s] at a
  rw [v,va s] at u
  rw [va s] at p
  exact u.cancel_left p l (a.trans b.symm)

end Balanced

end
end WeakUnits.Tiles
