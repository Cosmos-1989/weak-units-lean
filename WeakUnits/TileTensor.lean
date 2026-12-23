module
public import WeakUnits.TileStates

@[expose] public section

/-! # Horizontal multiplication of natural comparisons -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

namespace Strip
variable (P : Strip A B) (Q : Strip X Y)

theorem at_link (r : Pair e s t) :
    P.atPair s t ∶ P.cell ⊠ s ◇ B.F t ⟹ A.F (s ◇ t) := P.link r

theorem nat (r : Pair e s t) (l : f ∶ s ⟹ a) (k : g ∶ t ⟹ b) :
    P.cell ⊠ f ◇ B.F g ≫ P.atPair a b = P.atPair s t ≫ A.F (f ◇ g) := P.natural r l k

theorem tensor_natural (r : Pair e s t) (l : f ∶ s ⟹ a) (k : g ∶ t ⟹ b) :
    (P.cell ⊠ Q.cell) ⊠ f ◇ B.F (Y.F g) ≫ (P.tensorForm Q).val a b =
      (P.tensorForm Q).val s t ≫ A.F (X.F (f ◇ g)) := by
  have u := r.byIso l k
  have i := Q.face.link.h l
  have j := Y.act.map k
  have x := (P.face.link.h i).v (B.act.map j)
  rw [ha,P.tensor_eval Q u,P.tensor_eval Q r,← x.assoc (P.at_link (Q.pair u)) (A.act.map (Q.link u)),
    P.nat (Q.pair r) i j,(P.at_link (Q.pair r)).assoc (A.act.map (i.v j)) (A.act.map (Q.link u)),
    ← A.act.seq (i.v j) (Q.at_link u),Q.nat r l k,A.act.seq (Q.at_link r) (X.act.map (l.v k)),
    (P.at_link (Q.pair r)).assoc (A.act.map (Q.at_link r)) (A.act.map (X.act.map (l.v k)))]

def tensor : Strip (A.mul X) (B.mul Y) where
  cell := P.cell ⊠ Q.cell
  θ := P.tensorForm Q
  face := P.face.h Q.face
  start := (sh _ _).trans (by rw [P.start,Q.start]; exact (sh _ _).symm)
  finish := (th _ _).trans (by rw [P.finish,Q.finish]; exact (sh _ _).symm)
  link := P.tensor_link Q
  natural := P.tensor_natural Q

theorem tensor_cell : (P.tensor Q).cell = P.cell ⊠ Q.cell := rfl
theorem tensor_θ (r : Pair e s t) :
    (P.tensor Q).atPair s t = P.atPair (Q.cell ⊠ s) (Y.F t) ≫ A.F (Q.atPair s t) :=
  P.tensor_eval Q r

theorem ext {P Q : Strip A B} (h : P.cell = Q.cell)
    (k : ∀ s t, Pair e s t → P.atPair s t = Q.atPair s t) : P = Q := by
  have u : P.θ = Q.θ := Form.ext k
  cases P
  cases Q
  cases h
  cases u
  rfl

end Strip

end
end WeakUnits.Tiles
