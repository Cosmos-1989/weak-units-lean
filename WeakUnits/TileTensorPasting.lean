module
public import WeakUnits.TilePasting

@[expose] public section

/-! # Horizontal products preserve the two-step comparison -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

namespace Pasting
variable {P : Strip A B} {Q : Strip B C} {R : Strip A C}
    {P' : Strip X Y} {Q' : Strip Y Z} {R' : Strip X Z}
    (p : Pasting P Q R m)
include p

theorem tensor (p' : Pasting P' Q' R' n) :
    Pasting (P.tensor P') (Q.tensor Q') (R.tensor R') (m ⊠ n) := by
  constructor
  · have i := p.edge.h p'.edge
    rw [interchange (P.finish.trans Q.start.symm) (P'.finish.trans Q'.start.symm)] at i
    exact i
  intro s t q h w r
  have y := r.last h w
  have a := P'.pair y
  have b := Q'.pair r
  have d := R'.pair (r.first h)
  have l := P'.face.h h
  have z := P'.pair_v Q' w
  have g := p'.edge.h (h.v r.fst).link
  rw [interchange (P'.finish.trans Q'.start.symm) w] at g
  have i := p.split l z b g
  have k := ((P.face.link.h l.link).v (Q.at_link b))
  have j := P.at_link (b.last l z)
  have o := g.v (Z.act.face _ r.snd).link
  have t₁ := R'.at_link (r.first h)
  have t₂ := (R.at_link d)
  have v := A.act.map t₁
  have u := A.act.map o
  have m₁ := (p.edge.h g).v (C.act.face _ (Z.act.face _ r.snd)).link
  have t₃ := (P.face.link.h l.link).v (B.act.map (Q'.at_link r))
  have t₄ := (l.link.v (Q'.at_link r))
  have t₅ := P.at_link a
  have t₆ := P'.at_link y
  rw [va] at u
  change (m ⊠ n) ⊠ (s ◇ t) ◇ C.F (Z.F q) ≫ (R.tensor R').atPair (s ◇ t) q =
    (P.cell ⊠ P'.cell) ⊠ s ◇ (Q.tensor Q').atPair t q ≫ (P.tensor P').atPair s (t ◇ q)
  rw [R.tensor_θ R' (r.first h),Q.tensor_θ Q' r,P.tensor_θ P' y,ha,ha,
    ← m₁.assoc t₂ v,i, k.assoc (j.seq u) v,j.assoc u v,← A.act.seq o t₁,p'.square h w r,
    A.act.seq t₄ t₆,← j.assoc (A.act.map t₄) (A.act.map t₆),
    ← P.nat (b.last l z) l.link (Q'.at_link r),t₃.assoc t₅ (A.act.map t₆),
    (P.face.h l).left_v (Q.at_link b) (B.act.map (Q'.at_link r)),k.assoc t₃
      (t₅.seq (A.act.map t₆))]

end Pasting

end
end WeakUnits.Tiles
