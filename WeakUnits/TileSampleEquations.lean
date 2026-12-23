module
public import WeakUnits.TileSamples

@[expose] public section

/-! # Naturality and compatibility of the initial change of boundary -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

variable {p : G.Cell}
namespace Sample
variable (d : Sample U p m a b k)
include d

theorem natural (i : G.tgt s = e) (l : f ∶ s ⟹ t) :
    a ⊠ f ◇ b ≫ outcome U p m a b k t = outcome U p m a b k s ≫ U.state.F f := by
  have j := l.tgt.trans i
  have h := d.head_link l.dom i
  have w := d.head_link l.cod j
  have c := (d.face.link.h l).v d.base.link
  have r := U.state.unit.face.link.h l
  have z := r.v d.edge.dom.link
  have y := r.dom.link.v d.edge
  have u := U.eval_link d.unit d.atEnd l.dom i
  have v := U.eval_link d.unit d.atEnd l.cod j
  apply h.cancel_left (c.seq (d.outcome_link l.cod j)) ((d.outcome_link l.dom i).seq (U.state.act.map l))
  rw [← h.assoc c (d.outcome_link l.cod j),← d.head_nat i l,z.assoc w (d.outcome_link l.cod j),
    d.triangle l.cod j,← z.assoc (r.cod.link.v d.edge) v,r.v_slide d.edge,
    y.assoc (r.v d.edge.cod.link) v,U.eval_nat d.unit d.atEnd i l,
    ← h.assoc (d.outcome_link l.dom i) (U.state.act.map l),d.triangle l.dom i,
    y.assoc u (U.state.act.map l)]

theorem head_law (r : Pair e s t) :
    U.state.p ⊠ s ◇ headMap U p m a b t =
      (U.state.m ◇ a) ⊠ (s ◇ right p m t) ◇ b := by
  have z := r.endAt.trans d.atEnd.symm
  have l := U.state.unit.lam d.face d.start
  have w := d.unit.rho r.snd z
  unfold headMap
  rw [← va,← interchange (U.state.unit.loop.trans (l.start.trans (sv _ _)).symm)
    (r.mid.trans (w.start.trans (sv _ _)).symm), (U.state.unit.left_lift d.face d.start).2]

theorem head_square (r : Pair e s t) :
    U.state.p ⊠ s ◇ headMap U p m a b t ≫ left U.state.p U.state.m a ⊠ (s ◇ t) ◇ b =
      U.state.m ⊠ (s ◇ t) ◇ a ⊠ p ◇ b ≫ headMap U p m a b (s ◇ t) := by
  have z := r.endAt.trans d.atEnd.symm
  have l := U.state.unit.lam d.face d.start
  have y := U.state.unit.reduce.finish.trans ((tv _ _).trans (U.state.unit.loop.trans d.start.symm))
  have w := d.unit.rho (r.fst.v r.snd) ((tv s t).trans z)
  have f := U.state.unit.reduce.v d.face.link
  unfold headMap
  rw [← va (U.state.m ⊠ (s ◇ t)),← interchange y ((tv s t).trans z)]
  have a₀ := d.head_law r
  unfold headMap at a₀
  rw [a₀,← d.unit.rho_mul r.fst r.snd z,
    ← d.base.right_v (f.h w) (l.h w.cod.link),
    ← d.base.right_v (f.h w.dom.link) (l.h w),← f.h_seq l w w.cod.link,
    ← f.h_seq l w.dom.link w,w.left,w.right]

end Sample

end
end WeakUnits.Tiles
