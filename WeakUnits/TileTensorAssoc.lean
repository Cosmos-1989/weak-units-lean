module
public import WeakUnits.TileTensor

@[expose] public section

/-! # Strict associativity of horizontal actions -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

namespace Strip

theorem hext {P : Strip A B} {Q : Strip X Y} (i : A = X) (j : B = Y)
    (h : P.cell = Q.cell) (k : ∀ s t, Pair e s t → P.atPair s t = Q.atPair s t) : HEq P Q := by
  cases i
  cases j
  exact heq_of_eq (ext h k)

variable (P : Strip A B) (Q : Strip X Y) (R : Strip C Z)

theorem tensor_assoc :
    HEq ((P.tensor Q).tensor R) (P.tensor (Q.tensor R)) := by
  refine hext (A.assoc _ _) (B.assoc _ _) (ha _ _ _) ?_
  intro s t r
  rw [(P.tensor Q).tensor_θ R r,P.tensor_θ Q (R.pair r),P.tensor_θ (Q.tensor R) r,
    Q.tensor_θ R r,Q.tensor_cell,ha,A.act.seq (Q.at_link (R.pair r)) (X.act.map (R.at_link r))]
  exact (P.at_link (Q.pair (R.pair r))).assoc
    (A.act.map (Q.at_link (R.pair r))) (A.act.map (X.act.map (R.at_link r)))

theorem pair_v (Q : Strip B C) (z : G.tgt s = G.src t) :
    G.tgt (P.cell ⊠ s) = G.src (Q.cell ⊠ t) := by
  rw [th,sh,P.finish,Q.start,z]

end Strip

end
end WeakUnits.Tiles
