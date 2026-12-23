module
public import WeakUnits.BandComposition

@[expose] public section

/-! # Two-dimensional faces indexed by lengths of positive words -/
namespace WeakUnits.Tiles
noncomputable section
variable {G : Grid} {D : Domain G}

/-- A strictly associative double system indexed by positive powers.
Index i denotes length i+1. Each pair of words has a chosen generator.
All parallel faces have a distinguished comparison, and these comparisons
respect each product. Vertical loops map to marked faces. -/
structure PowerSelector (D : Domain G) (e : G.Obj) where
  word : Nat → G.Obj
  start : word 0 = e
  prod : ∀ i j, word (i+j+1) = word i ⊛ word j
  S : Nat → Nat → Type
  gen : ∀ i j, S i j
  v : ∀ {i j k}, S i j → S j k → S i k
  h : ∀ {i j k l}, S i j → S k l → S (i+k+1) (j+l+1)
  va : ∀ {i j k l} (a : S i j) (b : S j k) (c : S k l), v (v a b) c = v a (v b c)
  ha : ∀ {i j k l r s} (a : S i j) (b : S k l) (c : S r s), HEq (h (h a b) c) (h a (h b c))
  exchange : ∀ {i j k l r s} (a : S i j) (b : S j k) (c : S l r) (d : S r s),
    h (v a b) (v c d) = v (h a c) (h b d)
  val : ∀ {i j}, S i j → G.Cell
  face : ∀ {i j} (a : S i j), Face (val a)
  src : ∀ {i j} (a : S i j), G.src (val a) = word i
  tgt : ∀ {i j} (a : S i j), G.tgt (val a) = word j
  loop : ∀ {i} (a : S i i), D.marked (val a)
  vert : ∀ {i j k} (a : S i j) (b : S j k), val (v a b) = val a ◇ val b
  hor : ∀ {i j k l} (a : S i j) (b : S k l), val (h a b) = val a ⊠ val b
  top : ∀ {i j}, S i j → S i j → G.Cell
  link : ∀ {i j} (a b : S i j), top a b ∶ val a ⟹ val b
  one : ∀ {i j} (a : S i j), top a a = val a
  mul : ∀ {i j} (a b c : S i j), top a b ≫ top b c = top a c
  top_v : ∀ {i j k} (a b : S i j) (c d : S j k), top a b ◇ top c d = top (v a c) (v b d)
  top_h : ∀ {i j k l} (a b : S i j) (c d : S k l), top a b ⊠ top c d = top (h a c) (h b d)

namespace Free
variable (E : Free D) {i j k l r s : Nat}

def pow : Nat → Action D (G.src E.p)
  | 0 => E.first
  | i+1 => (pow i).mul E.first

theorem pow_mul (i j : Nat) : E.pow (i+j+1) = (E.pow i).mul (E.pow j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (E.pow (i+j+1)).mul E.first = _
    rw [ih,Action.assoc]
    rfl

abbrev Arrows (i j : Nat) :=
  {P : Band D (G.src E.p) // P.src = E.pow i ∧ P.tgt = E.pow j}

def generate (i j : Nat) : E.Arrows i j :=
  ⟨⟨E.pow i,E.pow j,E.choose _ _⟩,rfl,rfl⟩

theorem meets (a : E.Arrows i j) (b : E.Arrows j k) : a.val.tgt = b.val.src :=
  a.property.2.trans b.property.1.symm

def seq (a : E.Arrows i j) (b : E.Arrows j k) : E.Arrows i k :=
  ⟨a.val.seq b.val,(Band.seq_src (E.meets a b)).trans a.property.1,
    (Band.seq_tgt (E.meets a b)).trans b.property.2⟩

def tensor (a : E.Arrows i j) (b : E.Arrows k l) : E.Arrows (i+k+1) (j+l+1) :=
  ⟨a.val.tensor b.val,by
    change a.val.src.mul b.val.src = _
    rw [a.property.1,b.property.1,pow_mul],by
    change a.val.tgt.mul b.val.tgt = _
    rw [a.property.2,b.property.2,pow_mul]⟩

theorem parallel (a b : E.Arrows i j) : Band.Parallel a.val b.val :=
  ⟨a.property.1.trans b.property.1.symm,a.property.2.trans b.property.2.symm⟩

end Free

end
end WeakUnits.Tiles
