module
public import WeakUnits.MatchingTensor

@[expose] public section

/-! # Existence and uniqueness of compatible top cells by cancellation -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}


namespace Balanced
variable {P P' : Balanced U V} {Q Q' : Balanced V W}

def Detects (P Q : Balanced U V) (p : G.Cell) : Prop :=
  Fully (fun f => f ⊠ p ◇ V.state.F p) P.strip.cell Q.strip.cell

structure Comparison (P Q : Balanced U V) : Prop where
  exists_match : ∃ f, Match P.strip Q.strip f
  unique : ∀ {f g}, Match P.strip Q.strip f → Match P.strip Q.strip g → f = g

theorem compare {p : G.Cell} (u : UnitData p m) (v : G.src p = e)
    (c : P.Detects P' p) : Comparison P P' := by
  have r : Pair e p p := ⟨u.face,u.face,u.loop,u.loop.trans v⟩
  have a := P.strip.at_link r
  have b := P'.strip.at_link r
  have h := V.state.act.face _ u.face
  constructor
  · obtain ⟨f,l,w⟩ := c.onto (a.seq b.symm)
    refine ⟨f,unit_test u v l ?_⟩
    unfold Agrees
    dsimp only at w
    rw [w,a.assoc b.symm b,b.redo,a.right]
  intro f g i j
  apply c.cancel i.edge j.edge
  exact b.cancel_right ((i.edge.h u.face.link).v h.link) ((j.edge.h u.face.link).v h.link)
    ((i.test r).trans (j.test r).symm)

namespace Comparison
variable (v : Comparison P P')

def arrow := v.exists_match.choose
theorem match_arrow : Match P.strip P'.strip v.arrow := v.exists_match.choose_spec

theorem one (v : Comparison P P) : v.arrow = P.strip.cell :=
  v.unique v.match_arrow (Match.id _)

theorem seq {P'' : Balanced U V} (u : Comparison P' P'') (c : Comparison P P'') :
    v.arrow ≫ u.arrow = c.arrow :=
  c.unique (Match.seq v.match_arrow u.match_arrow) c.match_arrow

theorem vertical (u : Comparison Q Q') (c : Comparison (P.seq Q) (P'.seq Q')) :
    v.arrow ◇ u.arrow = c.arrow :=
  c.unique (match_seq v.match_arrow u.match_arrow) c.match_arrow

theorem horizontal {T T' : Balanced M N} (u : Comparison T T')
    (c : Comparison (P.tensor T) (P'.tensor T')) :
    v.arrow ⊠ u.arrow = c.arrow :=
  c.unique (Match.tensor v.match_arrow u.match_arrow) c.match_arrow

end Comparison
end Balanced

end
end WeakUnits.Tiles
