module
public import WeakUnits.BalancedLaws

@[expose] public section

/-! # Top cells compatible with the comparisons -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

def Agrees (P Q : Strip A B) (k s t : G.Cell) : Prop :=
  k ⊠ s ◇ B.F t ≫ Q.atPair s t = P.atPair s t

structure Match (P Q : Strip A B) (k : G.Cell) : Prop where
  edge : k ∶ P.cell ⟹ Q.cell
  test : ∀ {s t}, Pair e s t → Agrees P Q k s t

namespace Match
variable {P P' : Strip A B} {Q Q' : Strip B C} {R R' : Strip A C}

theorem id (P : Strip A B) : Match P P P.cell :=
  ⟨P.face.link,fun r => (P.at_link r).left⟩

theorem seq {P'' : Strip A B} (p : Match P P' f) (q : Match P' P'' g) :
    Match P P'' (f ≫ g) := by
  refine ⟨p.edge.seq q.edge,?_⟩
  intro s t r
  have h := B.act.face _ r.snd
  have i := p.test r
  have j := q.test r
  unfold Agrees at *
  rw [r.fst.right_h p.edge q.edge,h.right_v (p.edge.h r.fst.link) (q.edge.h r.fst.link),
    ((p.edge.h r.fst.link).v h.link).assoc ((q.edge.h r.fst.link).v h.link) (P''.at_link r),j,i]

theorem transport (z : f ∶ P.cell ⟹ P'.cell) (r : Pair e s t)
    (i : g ∶ s ⟹ a) (j : u ∶ t ⟹ b) (w : Agrees P P' f s t) : Agrees P P' f a b := by
  have l := B.act.map j
  have v := r.byIso i j
  have d : P.cell ⊠ g ◇ B.F u ≫ f ⊠ a ◇ B.F b =
      f ⊠ s ◇ B.F t ≫ P'.cell ⊠ g ◇ B.F u := by
    rw [← (P.face.link.h i).v_seq (z.h i.cod.link) l l.cod.link,
      ← (z.h i.dom.link).v_seq (P'.face.link.h i) l.dom.link l,l.right,l.left,z.h_slide i]
  have m := P'.at_link r
  have t₀ := A.act.map (i.v j)
  have y := (P.face.link.h i).v l
  have s₀ := (z.h r.fst.link).v l.dom.link
  have s₁ := (z.h v.fst.link).v l.cod.link
  apply y.cancel_left (s₁.seq (P'.at_link v)) (P.at_link v)
  unfold Agrees at w
  rw [← y.assoc s₁ (P'.at_link v),d,s₀.assoc ((P'.face.link.h i).v l) (P'.at_link v),
    P'.nat r i j,← s₀.assoc m t₀,w,P.nat r i j]

end Match

end
end WeakUnits.Tiles
