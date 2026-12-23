module
public import WeakUnits.TileLift

@[expose] public section

/-! # Naturality of the two-variable lift -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Lift
variable (H : Lift U V a b)

theorem head_nat (r : Pair e s t) (i : f ∶ s ⟹ c) (j : g ∶ t ⟹ k) :
    a ⊠ f ◇ V.state.p ⊠ g ◇ b ≫ a ⊠ c ◇ H.tgt.val k =
      a ⊠ s ◇ H.tgt.val t ≫ a ⊠ f ◇ V.state.F g := by
  have z := H.tgt.link r.snd r.endAt
  have w := H.tgt.link j.cod (j.tgt.trans r.endAt)
  have u := H.src.face.link.h i
  have l := (H.tgt.face.link.h j).v H.tgt.base.link
  rw [← u.v_seq u.cod.link l w,← u.dom.link.v_seq u z (V.state.act.map j),u.right,u.left,
    H.tgt.natural r.endAt j]

include H in
theorem tail_nat (r : Pair e s t) (i : f ∶ s ⟹ c) (j : g ∶ t ⟹ k) :
    a ⊠ f ◇ V.state.p ⊠ g ◇ b ≫ right V.state.p V.state.m a ⊠ (c ◇ k) ◇ b =
      right V.state.p V.state.m a ⊠ (s ◇ t) ◇ b ≫ a ⊠ (f ◇ g) ◇ b := by
  have y := V.state.unit.rho H.src.face H.finish
  have x := i.v j
  rw [← va,← interchange H.finish (i.finish.trans (r.mid.trans j.start.symm)),
    ← H.src.base.right_v (y.dom.link.h x) (y.h x.cod.link),
    ← H.src.base.right_v (y.h x.dom.link) (y.cod.link.h x),y.h_slide x]

theorem natural (r : Pair e s t) (i : f ∶ s ⟹ c) (j : g ∶ t ⟹ k) :
    a ⊠ f ◇ V.state.F g ≫ H.φ.val c k = H.φ.val s t ≫ U.state.F (f ◇ g) := by
  have d := r.byIso i j
  have u := (H.src.face.link.h i).v (V.state.act.map j)
  have l := (H.src.face.link.h i).v ((H.tgt.face.link.h j).v H.src.base.link)
  have w := (H.src.face.link.h (i.v j)).v H.src.base.link
  have y := U.state.act.map (i.v j)
  apply (H.head r).cancel_left (u.seq (H.phi_link d)) ((H.phi_link r).seq y)
  rw [← (H.head r).assoc u (H.phi_link d),← H.head_nat r i j,l.assoc (H.head d) (H.phi_link d),
    H.triangle d,← l.assoc (H.tail d) (H.out d),H.tail_nat r i j,(H.tail r).assoc w (H.out d),
    H.src.natural ((tv s t).trans r.endAt) (i.v j),← (H.head r).assoc (H.phi_link r) y,H.triangle r,
    (H.tail r).assoc (H.out r) y]

def strip : Strip U.state V.state where
  cell := a
  θ := H.φ
  face := H.src.face
  start := H.src.start
  finish := H.finish
  link := H.phi_link
  natural := H.natural
end Lift

end
end WeakUnits.Tiles
