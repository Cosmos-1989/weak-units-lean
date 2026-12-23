module
public import WeakUnits.TileForms

@[expose] public section

/-! # States and natural comparisons on their actions -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

structure State (D : Domain G) (e : G.Obj) where
  p : G.Cell
  m : G.Cell
  F : G.Cell → G.Cell
  marked : D.marked p
  unit : UnitData p m
  act : IsAction e p F

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

namespace State

def mul (A B : State D e) : State D e :=
  ⟨A.p ⊠ B.p,A.m ⊠ B.m,A.F ∘ B.F,D.tensor A.marked B.marked,
    A.unit.prod B.unit (D.regular (D.tensor A.marked B.marked)),A.act.mul B.act⟩

theorem ext (h : A.p = B.p) (k : A.m = B.m) (t : A.F = B.F) : A = B := by
  cases A
  cases B
  cases h
  cases k
  cases t
  rfl

theorem assoc (A B C : State D e) : (A.mul B).mul C = A.mul (B.mul C) :=
  ext (ha _ _ _) (ha _ _ _) rfl

end State

structure Strip (A B : State D e) where
  cell : G.Cell
  θ : Form e
  face : Face cell
  start : G.src cell = G.src A.p
  finish : G.tgt cell = G.src B.p
  link : ∀ {s t}, Pair e s t → θ.val s t ∶ cell ⊠ s ◇ B.F t ⟹ A.F (s ◇ t)
  natural : ∀ {s t a b f g}, Pair e s t → f ∶ s ⟹ a → g ∶ t ⟹ b →
    cell ⊠ f ◇ B.F g ≫ θ.val a b = θ.val s t ≫ A.F (f ◇ g)

namespace Strip
variable (P : Strip A B) (Q : Strip X Y)

abbrev atPair (P : Strip A B) (s t : G.Cell) := P.θ.val s t

theorem pair (r : Pair e s t) : Pair e (P.cell ⊠ s) (B.F t) :=
  ⟨P.face.h r.fst,B.act.face _ r.snd,by rw [th,P.finish,r.mid,B.act.start],B.act.finish _⟩

def tensorForm (P : Strip A B) (Q : Strip X Y) :=
  Form.make e fun s t => P.atPair (Q.cell ⊠ s) (Y.F t) ≫ A.F (Q.atPair s t)

theorem tensor_eval (r : Pair e s t) :
    (P.tensorForm Q).val s t = P.atPair (Q.cell ⊠ s) (Y.F t) ≫ A.F (Q.atPair s t) :=
  Form.at_pair _ r

theorem tensor_link (r : Pair e s t) :
    (P.tensorForm Q).val s t ∶ (P.cell ⊠ Q.cell) ⊠ s ◇ B.F (Y.F t) ⟹ A.F (X.F (s ◇ t)) := by
  rw [P.tensor_eval Q r,ha]
  exact (P.link (Q.pair r)).seq (A.act.map (Q.link r))

end Strip

/-- A comparison between the two-step and one-step actions. -/
structure Pasting (P : Strip A B) (Q : Strip B C) (R : Strip A C) (m : G.Cell) : Prop where
  edge : m ∶ P.cell ◇ Q.cell ⟹ R.cell
  square : ∀ {s t q}, Face s → G.tgt s = G.src t → Pair e t q →
    m ⊠ (s ◇ t) ◇ C.F q ≫ R.atPair (s ◇ t) q =
      P.cell ⊠ s ◇ Q.atPair t q ≫ P.atPair s (t ◇ q)

end
end WeakUnits.Tiles
