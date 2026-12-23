module
public import WeakUnits.TileJoin

@[expose] public section

/-! # Independence of the chosen split and naturality of descent -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Balanced
variable (P : Balanced U V) (Q : Balanced V W)


theorem glue_split (hs : Face s) (h : G.tgt s = G.src t) (r : Pair e t q) :
    P.carried Q (s ◇ t) q = P.step Q s t q := by
  let z := G.src s
  have u := D.unitAt z
  have l := u.lam hs (D.srcAt z).symm
  have b := P.typed Q hs h r
  have v := (P.descent Q (r.first hs) (sv s t)).2
  rw [u.lam_mul hs r.fst (D.srcAt z).symm] at v
  have m := P.change_split Q l.dom ((tv _ _).trans h) r l r.fst.link r.snd.link
  have d : P.step Q (D.idAt z ◇ s) t q = P.step Q (D.idAt z) (s ◇ t) q :=
    P.shift Q u.face hs (D.tgtAt z) h r
  rw [d] at m
  exact (W.state.in_link (P.both_face Q) (l.v r.fst.link) r.snd.link).cancel_left
    (P.glue_link Q (r.first hs)) b (v.trans m.symm)

theorem glue_natural (r : Pair e s t) (l : f ∶ s ⟹ a) (k : g ∶ t ⟹ b) :
    W.state.input (P.both Q) f g ≫ P.carried Q a b =
    P.carried Q s t ≫ U.state.output f g := by
  let z := G.src s
  have u := D.unitAt z
  have h := P.both_face Q
  have d := r.byIso l k
  have v := (P.descent Q r rfl).2
  have v' := (P.descent Q d l.src).2
  have i := u.lam r.fst (D.srcAt z).symm
  have j := u.lam d.fst (l.src.trans (D.srcAt z).symm)
  have n := u.lam_nat l (D.srcAt z).symm
  have a₀ := W.state.in_link h i r.snd.link
  have a₁ := W.state.in_link h l k
  have a₂ := W.state.in_link h (u.face.link.v l) k
  have a₃ := W.state.in_link h j d.snd.link
  have b₁ := P.glue_link Q d
  have b₀ := P.glue_link Q r
  have c := U.state.out_link l k
  have e₀ := U.state.out_link i r.snd.link
  have e₁ := U.state.out_link j d.snd.link
  have b₂ := P.typed Q u.face (D.tgtAt z) r
  have b₃ := P.typed Q u.face ((D.tgtAt z).trans l.src.symm) d
  apply a₀.cancel_left (a₁.seq b₁) (b₀.seq c)
  rw [← a₀.assoc a₁ b₁,← a₀.assoc b₀ c,v,W.state.in_seq h i r.snd.link l k,k.left,
    ← n,← k.right,← W.state.in_seq h (u.face.link.v l) k j d.snd.link,a₂.assoc a₃ b₁,
    v',← a₂.assoc b₃ e₁,P.change_split Q u.face (D.tgtAt z) r u.face.link l k,
    b₂.assoc (U.state.out_link (u.face.link.v l) k) e₁,
    U.state.out_seq (u.face.link.v l) k j d.snd.link,k.right,n,b₂.assoc e₀ c,
    U.state.out_seq i r.snd.link l k,k.left]
end Balanced

end
end WeakUnits.Tiles
