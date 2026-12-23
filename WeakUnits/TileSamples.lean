module
public import WeakUnits.TileSlice

@[expose] public section

/-! # Extension from the value at a single unit -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}


variable {p : G.Cell}

structure Sample (U : Power D e) (p m a b k : G.Cell) : Prop where
  unit : UnitData p m
  atEnd : G.src p = e
  face : Face a
  base : Face b
  start : G.src a = G.src U.state.p
  edge : k ∶ a ⊠ p ◇ b ⟹ U.state.F p

namespace Sample
variable (d : Sample U p m a b k)

def headMap (U : Power D e) (p m a b t : G.Cell) :=
  left U.state.p U.state.m a ⊠ right p m t ◇ b

def outcome (U : Power D e) (p m a b k t : G.Cell) :=
  (headMap U p m a b t)⁻ ≫ U.state.p ⊠ t ◇ k ≫ U.eval p m t

include d
theorem head_link (h : Face s) (i : G.tgt s = e) :
    headMap U p m a b s ∶ U.state.p ⊠ s ◇ a ⊠ p ◇ b ⟹ a ⊠ s ◇ b := by
  have v := i.trans d.atEnd.symm
  have w := U.state.unit.lam d.face d.start
  have r := (w.h (d.unit.rho h v)).v d.base.link
  rw [interchange (U.state.unit.loop.trans d.start.symm) v,va] at r
  exact r

theorem outcome_link (h : Face s) (i : G.tgt s = e) :
    outcome U p m a b k s ∶ a ⊠ s ◇ b ⟹ U.state.F s :=
  (d.head_link h i).symm.seq ((((U.state.unit.face.h h).link).v d.edge).seq
    (Power.eval_link d.unit d.atEnd U h i))

theorem triangle (h : Face s) (i : G.tgt s = e) :
    headMap U p m a b s ≫ outcome U p m a b k s = U.state.p ⊠ s ◇ k ≫ U.eval p m s := by
  have l := d.head_link h i
  have r := (((U.state.unit.face.h h).link).v d.edge).seq (Power.eval_link d.unit d.atEnd U h i)
  unfold outcome
  rw [← l.assoc l.symm r,l.undo,r.left]

theorem head_nat (i : G.tgt s = e) (l : f ∶ s ⟹ t) :
    U.state.p ⊠ f ◇ a ⊠ p ◇ b ≫ headMap U p m a b t =
      headMap U p m a b s ≫ a ⊠ f ◇ b := by
  have w := U.state.unit.lam d.face d.start
  have r := d.unit.rho l.dom (i.trans d.atEnd.symm)
  have v := d.unit.rho l.cod (l.tgt.trans (i.trans d.atEnd.symm))
  have y := U.state.unit.loop.trans d.start.symm
  have x := l.finish.trans (i.trans d.atEnd.symm)
  unfold headMap
  rw [← va,← interchange y x,← d.base.right_v (w.dom.link.h (l.v d.unit.face.link)) (w.h v),
    ← d.base.right_v (w.h r) (w.cod.link.h l),← w.dom.link.h_seq w (l.v d.unit.face.link) v,
    ← w.h_seq w.cod.link r l,w.left,w.right,d.unit.rho_nat l (i.trans d.atEnd.symm)]
end Sample

end
end WeakUnits.Tiles
