module
public import WeakUnits.TileActionChoice

@[expose] public section

/-! # Balanced expressions with their two actions as endpoints -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

structure Band (D : Domain G) (e : G.Obj) where
  src : Action D e
  tgt : Action D e
  tile : Balanced src.power tgt.power

namespace Band
variable {P Q R S T L : Band D e}

abbrev cell (P : Band D e) := P.tile.strip.cell

def tensor (P Q : Band D e) : Band D e :=
  ⟨P.src.mul Q.src,P.tgt.mul Q.tgt,P.tile.tensor Q.tile⟩

def splice (P Q : Band D e) (h : P.tgt = Q.src) : Band D e :=
  ⟨P.src,Q.tgt,P.tile.seq (show Balanced P.tgt.power Q.tgt.power from h.symm ▸ Q.tile)⟩

def seq (P Q : Band D e) : Band D e := by
  classical
  exact if i : P.tgt = Q.src then P.splice Q i else P

theorem join (i : P.tgt = Q.src) : P.seq Q = P.splice Q i := dite_eq_left i

theorem seq_src (h : P.tgt = Q.src) : (P.seq Q).src = P.src := by rw [join h]; rfl
theorem seq_tgt (h : P.tgt = Q.src) : (P.seq Q).tgt = Q.tgt := by rw [join h]; rfl
theorem seq_cell (h : P.tgt = Q.src) : (P.seq Q).cell = P.cell ◇ Q.cell := by
  rw [join h]
  cases P
  cases Q
  dsimp at h
  cases h
  rfl

theorem ext (p : P.src = Q.src) (q : P.tgt = Q.tgt) (r : HEq P.tile Q.tile) : P = Q := by
  cases P
  cases Q
  cases p
  cases q
  cases r
  rfl

theorem tensor_assoc : (P.tensor Q).tensor R = P.tensor (Q.tensor R) :=
  ext (P.src.assoc _ _) (P.tgt.assoc _ _) (P.tile.tensor_assoc _ _)

theorem seq_assoc (i : P.tgt = Q.src) (j : Q.tgt = R.src) : (P.seq Q).seq R = P.seq (Q.seq R) := by
  rw [join i,join j,join (P := P.splice Q i) (Q := R) j,join (P := P) (Q := Q.splice R j) i]
  cases P
  cases Q
  cases R
  dsimp at i j
  cases i
  cases j
  exact ext rfl rfl (heq_of_eq (Balanced.seq_assoc _ _ _))

theorem exchange (i : P.tgt = Q.src) (j : R.tgt = S.src) :
    (P.tensor R).seq (Q.tensor S) = (P.seq Q).tensor (R.seq S) := by
  have k : (P.tensor R).tgt = (Q.tensor S).src := by
    change P.tgt.mul R.tgt = Q.src.mul S.src
    rw [i,j]
  rw [join k,join i,join j]
  cases P
  cases Q
  cases R
  cases S
  dsimp at i j
  cases i
  cases j
  exact ext rfl rfl (heq_of_eq (Balanced.exchange _ _ _ _))

end Band

end
end WeakUnits.Tiles
