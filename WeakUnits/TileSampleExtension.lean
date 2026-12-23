module
public import WeakUnits.TileSampleEquations

@[expose] public section

/-! # Extending one comparison to a slice of the action -/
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

theorem action (r : Pair e s t) :
    left U.state.p U.state.m a ⊠ (s ◇ t) ◇ b ≫ outcome U p m a b k (s ◇ t) =
      U.state.p ⊠ s ◇ outcome U p m a b k t ≫ U.I.atPair s t := by
  have z := (tv s t).trans r.endAt
  have v := r.fst.v r.snd
  have h := d.head_link v z
  have x := d.outcome_link v z
  have l := d.head_link r.snd r.endAt
  have y := d.outcome_link r.snd r.endAt
  have w := U.state.unit.face.h r.fst
  have e₀ := w.link.v l
  have e₁ := ((U.state.unit.lam d.face d.start).h v.link).v d.base.link
  rw [interchange (U.state.unit.loop.trans d.start.symm) r.mid,va] at e₁
  have e₂ := U.I.at_link r
  rw [U.value] at e₂
  have c := U.state.unit.reduce.h v.link
  have n := c.v d.edge.dom.link
  have g := U.eval_link d.unit d.atEnd v z
  have o := U.eval_link d.unit d.atEnd r.snd r.endAt
  have j := (U.state.unit.face.h r.snd).link.v d.edge
  have i := w.link.v o
  have t₁ := w.link.v j
  apply e₀.cancel_left (e₁.seq x) ((w.link.v y).seq e₂)
  rw [← e₀.assoc e₁ x,d.head_square r,n.assoc h x,d.triangle v z,
    ← n.assoc (c.cod.link.v d.edge) g,c.v_slide d.edge,
    ← e₀.assoc (w.link.v y) e₂,← w.left_v l y,d.triangle r.snd r.endAt,w.left_v j o,t₁.assoc i e₂,
    ← U.eval_law d.unit d.atEnd r,(c.dom.link.v d.edge).assoc (c.v d.edge.cod.link) g,
    interchange U.state.unit.loop r.mid,va]

omit d in
def extend (d : Sample U p m a b k) : Slice U a b where
  val := outcome U p m a b k
  face := d.face
  base := d.base
  start := d.start
  link := d.outcome_link
  natural := d.natural
  action := d.action

end Sample

end
end WeakUnits.Tiles
