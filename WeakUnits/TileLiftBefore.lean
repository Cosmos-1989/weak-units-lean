module
public import WeakUnits.TileLiftCorners

@[expose] public section

/-! # The left padding identity for a lifted comparison -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Lift
variable (H : Lift U V a b)

theorem before (hs : Face s) (i : G.tgt s = G.src t) (r : Pair e t q) :
    left U.state.p U.state.m a ⊠ (s ◇ t) ◇ V.state.F q ≫ H.φ.val (s ◇ t) q =
    U.state.p ⊠ s ◇ H.φ.val t q ≫ U.I.atPair s (t ◇ q) := by
  have x := r.first hs
  have y := r.last hs i
  have d := U.state.unit.face.h hs
  have m := H.tgt.link r.snd r.endAt
  have l := (U.state.unit.lam H.src.face H.src.start).h x.fst.link
  have l' := l
  rw [interchange (U.state.unit.loop.trans H.src.start.symm) i] at l'
  have v := H.phi_link r
  have u := H.phi_link x
  have f := U.I.at_link y
  rw [U.value] at f
  have c := d.link.v (H.head r)
  have w := (l'.v m.cod.link)
  rw [va] at w
  have k := l.v m.dom.link
  have o := (U.state.unit.lam H.src.face H.src.start).h (hs.v y.snd).link
  have z := o.v H.src.base.link
  rw [interchange (U.state.unit.loop.trans H.src.start.symm) y.mid,va] at z
  have t₀ := H.src.link (y.fst.v y.snd) ((tv _ _).trans y.endAt)
  have t₁ := H.out x
  have t₂ := d.link.v (H.tail r)
  have t₃ := d.link.v (H.out r)
  have h : U.state.p ⊠ s ◇ a ⊠ t ◇ H.tgt.val q ≫
      left U.state.p U.state.m a ⊠ (s ◇ t) ◇ V.state.F q =
    left U.state.p U.state.m a ⊠ (s ◇ t) ◇ V.state.p ⊠ q ◇ b ≫ a ⊠ (s ◇ t) ◇ H.tgt.val q := by
    have v := l.v_slide m
    rw [interchange (U.state.unit.loop.trans H.src.start.symm) i,va] at v
    exact v.symm
  rw [va s t q] at u
  apply c.cancel_left (w.seq u) ((d.link.v v).seq f)
  rw [← c.assoc w u,h,k.assoc (H.head x) u,H.triangle x,
    ← k.assoc (H.tail x) t₁,H.corner_pre hs i r,va s,
    t₂.assoc z t₀,H.src.action y,← c.assoc (d.link.v v) f,
    ← d.left_v (H.head r) v,H.triangle r,d.left_v (H.tail r) (H.out r),t₂.assoc t₃ f]

theorem pre : Pasting U.I H.strip H.strip (left U.state.p U.state.m a) := by
  constructor
  · rw [U.value]
    exact U.state.unit.lam H.src.face H.src.start
  intro s t q h i r
  rw [U.value]
  exact H.before h i r

end Lift

end
end WeakUnits.Tiles
