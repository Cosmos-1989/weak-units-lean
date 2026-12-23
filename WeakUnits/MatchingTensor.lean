module
public import WeakUnits.MatchingEvaluation

@[expose] public section

/-! # Compatible top cells are closed under the outer product -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Match
variable {P P' : Strip A B} {Q Q' : Strip B C} {R R' : Strip A C}

theorem tensor {T T' : Strip X Y} (p : Match P P' f) (q : Match T T' g) :
    Match (P.tensor T) (P'.tensor T') (f ⊠ g) := by
  refine ⟨p.edge.h q.edge,?_⟩
  intro s t r
  have d := T.pair r
  have v := T'.pair r
  have a := q.edge.h r.fst.link
  have b := (B.act.face _ d.snd)
  have i := (p.edge.h d.fst.link).v b.link
  have j := (P'.face.link.h a).v b.link
  have l := P'.at_link v
  have k := P'.at_link d
  have o := A.act.map (a.v d.snd.link)
  have u := A.act.map (T'.at_link r)
  have w : f ⊠ (g ⊠ s) = f ⊠ (T.cell ⊠ s) ≫ P'.cell ⊠ (g ⊠ s) := by
    rw [← p.edge.h_seq P'.face.link d.fst.link a,p.edge.right,a.left]
  have h := p.test d
  have z := q.test r
  unfold Agrees at *
  change (f ⊠ g) ⊠ s ◇ B.F (Y.F t) ≫ (P'.tensor T').atPair s t = (P.tensor T).atPair s t
  rw [ha,w,b.right_v (p.edge.h d.fst.link) (P'.face.link.h a),P.tensor_θ T r,
    P'.tensor_θ T' r,i.assoc j (l.seq u),← j.assoc l u,P'.nat d a d.snd.link,k.assoc o u,
    ← A.act.seq (a.v d.snd.link) (T'.at_link r),z,← i.assoc k (A.act.map (T.at_link r)),h]

end Match

end
end WeakUnits.Tiles
