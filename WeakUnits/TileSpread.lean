module
public import WeakUnits.BalancedStrips

@[expose] public section

/-! # Two consecutive comparisons evaluated on a split input -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

namespace Strip
variable (P : Strip A B) (Q : Strip B C)

def spread (s t q : G.Cell) : G.Cell :=
  P.cell ⊠ s ◇ Q.atPair t q ≫ P.atPair s (t ◇ q)

theorem spread_link (h : Face s) (w : G.tgt s = G.src t) (r : Pair e t q) :
    P.spread Q s t q ∶ (P.cell ◇ Q.cell) ⊠ (s ◇ t) ◇ C.F q ⟹ A.F ((s ◇ t) ◇ q) := by
  have j := (((P.face.h h).link).v (Q.at_link r)).seq (P.at_link (r.last h w))
  rw [interchange (P.finish.trans Q.start.symm) w,va,va s]
  exact j

theorem spread_nat (h : Face s) (w : G.tgt s = G.src t) (r : Pair e t q)
    (l : f ∶ s ⟹ a) (k : g ∶ t ⟹ b) (v : u ∶ q ⟹ c) :
    (P.cell ◇ Q.cell) ⊠ (f ◇ g) ◇ C.F u ≫ P.spread Q a b c =
      P.spread Q s t q ≫ A.F ((f ◇ g) ◇ u) := by
  have d := r.byIso k v
  have z := l.finish.trans (w.trans k.start.symm)
  have i := r.last h w
  have j := i.byIso l (k.v v)
  have t₁ := P.face.link.h l
  have t₂ := (Q.face.link.h k).v (C.act.map v)
  have t₃ := Q.at_link d
  have t₄ := Q.at_link r
  have t₅ := B.act.map (k.v v)
  have t₆ := A.act.map (l.v (k.v v))
  unfold spread
  rw [interchange (P.finish.trans Q.start.symm) z,va,va f,
    ← (t₁.v t₂).assoc ((P.face.h l.cod).link.v t₃) (P.at_link j),
    ← t₁.v_seq t₁.cod.link t₂ t₃,t₁.right,Q.nat r k v,
    ← t₁.left,t₁.dom.link.v_seq t₁ t₄ t₅,
    (t₁.dom.link.v t₄).assoc (t₁.v t₅) (P.at_link j),P.nat i l (k.v v),
    (t₁.dom.link.v t₄).assoc (P.at_link i) t₆]
end Strip

end
end WeakUnits.Tiles
