module
public import WeakUnits.TileReassociation

@[expose] public section

/-! # Whiskering the source and target of a comparison -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

namespace State
variable (U : State D e)
def input (a s t : G.Cell) := a ⊠ s ◇ U.F t
def output (s t : G.Cell) := U.F (s ◇ t)

theorem in_link (h : Face u) (l : f ∶ s ⟹ a) (k : g ∶ t ⟹ b) :
    U.input u f g ∶ U.input u s t ⟹ U.input u a b := (h.link.h l).v (U.act.map k)

theorem out_link (l : f ∶ s ⟹ a) (k : g ∶ t ⟹ b) :
    U.output f g ∶ U.output s t ⟹ U.output a b := U.act.map (l.v k)

theorem in_seq (h : Face u) (l : f ∶ s ⟹ a) (k : g ∶ t ⟹ b) (v : i ∶ a ⟹ c) (w : j ∶ b ⟹ r) :
    U.input u f g ≫ U.input u i j = U.input u (f ≫ i) (g ≫ j) := by
  unfold input
  rw [h.left_h l v,U.act.seq k w,(h.link.h l).v_seq (h.link.h v) (U.act.map k) (U.act.map w)]

theorem out_seq (l : f ∶ s ⟹ a) (k : g ∶ t ⟹ b) (v : i ∶ a ⟹ c) (w : j ∶ b ⟹ r) :
    U.output f g ≫ U.output i j = U.output (f ≫ i) (g ≫ j) := by
  unfold output
  rw [l.v_seq v k w,U.act.seq (l.v k) (v.v w)]
end State

variable {U V W M N L : Power D e}
namespace Balanced
variable (P : Balanced U V) (Q : Balanced V W)

abbrev both := P.cell ◇ Q.cell
theorem both_face : Face (P.both Q) := P.strip.face.v Q.strip.face

abbrev step := P.strip.spread Q.strip

theorem typed (h : Face s) (w : G.tgt s = G.src t) (r : Pair e t q) :
    P.step Q s t q ∶ W.state.input (P.both Q) (s ◇ t) q ⟹ U.state.output (s ◇ t) q :=
  P.strip.spread_link Q.strip h w r

theorem change_split (h : Face s) (w : G.tgt s = G.src t) (r : Pair e t q)
    (l : f ∶ s ⟹ a) (k : g ∶ t ⟹ b) (v : u ∶ q ⟹ c) :
    W.state.input (P.both Q) (f ◇ g) u ≫ P.step Q a b c =
      P.step Q s t q ≫ U.state.output (f ◇ g) u := P.strip.spread_nat Q.strip h w r l k v

end Balanced

end
end WeakUnits.Tiles
