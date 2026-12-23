module
public import WeakUnits.TileLiftBefore

@[expose] public section

/-! # The right padding identity and extension of a single comparison -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Lift
variable (H : Lift U V a b)

theorem after (hs : Face s) (i : G.tgt s = G.src t) (r : Pair e t q) :
    right V.state.p V.state.m a ⊠ (s ◇ t) ◇ V.state.F q ≫ H.φ.val (s ◇ t) q =
    a ⊠ s ◇ V.I.atPair t q ≫ H.φ.val s (t ◇ q) := by
  have x := r.first hs
  have y := r.last hs i
  have d := H.src.face.h hs
  have m := H.tgt.link r.snd r.endAt
  have l := (V.state.unit.rho H.src.face H.finish).h x.fst.link
  have l' := l
  rw [interchange H.finish i] at l'
  have v := H.phi_link y
  have u := H.phi_link x
  rw [va s t q] at u
  have f := V.I.at_link r
  rw [V.value] at f
  have n := (V.state.unit.face.h r.fst).link.v m
  have c := d.link.v n
  have w := l'.v m.cod.link
  rw [va] at w
  have k := l.v m.dom.link
  have p := (V.state.unit.reduce.h (r.fst.v r.snd).link).v H.src.base.link
  have j := H.tgt.link y.snd y.endAt
  have b₀ := H.tgt.action r
  rw [V.state.unit.lam_id] at b₀
  have h := (l.v_slide m).symm
  rw [interchange H.finish i,va] at h
  apply c.cancel_left (w.seq u) ((d.link.v f).seq v)
  rw [← c.assoc w u,h,k.assoc (H.head x) u,H.triangle x,H.corner_post i r,va s t q,
    ← c.assoc (d.link.v f) v,← d.left_v n f,← b₀,d.left_v p j,(d.link.v p).assoc (H.head y) v,
    H.triangle y]

theorem post : Pasting H.strip V.I H.strip (right V.state.p V.state.m a) := by
  constructor
  · rw [V.value]
    exact V.state.unit.rho H.src.face H.finish
  intro s t q h i r
  exact H.after h i r

def balanced : Balanced U V := ⟨H.strip,H.pre,H.post⟩

end Lift

def fromSample {p : G.Cell} (u : UnitData p m) (v : G.src p = e)
    (h : Face a) (x : G.src a = G.src U.state.p) (y : G.tgt a = G.src V.state.p)
    (l : k ∶ a ⊠ p ◇ V.state.F p ⟹ U.state.F p) : Balanced U V :=
  let d : Sample U p m a (V.state.F p) k := ⟨u,v,h,V.state.act.face _ u.face,x,l⟩
  let H : Lift U V a (V.state.F p) := ⟨d.extend,V.slice u v,y⟩
  H.balanced

end
end WeakUnits.Tiles
