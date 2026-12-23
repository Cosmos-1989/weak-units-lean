module
public import WeakUnits.TileTensorAssoc

@[expose] public section

/-! # Moving a comparison through a composable pair -/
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

theorem whisker (r : Pair e s t) (l : f ∶ s ⟹ a) :
    m ⊠ f ◇ C.F t ≫ R.atPair a t =
      m ⊠ s ◇ C.F t ≫ R.atPair s t ≫ A.F (f ◇ t) := by
  have u := C.act.face _ r.snd
  have d : m ⊠ f = m ⊠ s ≫ R.cell ⊠ f := by
    rw [← p.edge.h_seq R.face.link r.fst.link l,p.edge.right,l.left]
  rw [d,u.right_v (p.edge.h r.fst.link) (R.face.link.h l),
    ((p.edge.h r.fst.link).v u.link).assoc ((R.face.link.h l).v u.link)
      (R.at_link (r.byIso l r.snd.link)),R.nat r l r.snd.link]

theorem split (h : Face s) (w : G.tgt s = G.src t) (r : Pair e t q)
    (l : f ∶ s ◇ t ⟹ a) :
    m ⊠ f ◇ C.F q ≫ R.atPair a q =
      P.cell ⊠ s ◇ Q.atPair t q ≫ P.atPair s (t ◇ q) ≫ A.F (f ◇ q) := by
  have x := (P.face.link.h h.link).v (Q.at_link r)
  have y := P.at_link (r.last h w)
  have z := A.act.map (l.v r.snd.link)
  rw [va] at z
  rw [p.whisker (r.first h) l,← ((p.edge.h (h.v r.fst).link).v (C.act.face _ r.snd).link).assoc
    (R.at_link (r.first h)) (A.act.map (l.v r.snd.link)),p.square h w r,x.assoc y z]

end Pasting

end
end WeakUnits.Tiles
