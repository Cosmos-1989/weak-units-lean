module
public import WeakUnits.OrdinaryNerve

@[expose] public section

/-! # Natural transformations act on nerves by simplicial homotopies -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

variable {F G : Fun J K} {a b c : J.Obj}

structure Change (F G : Fun J K) where
  val : ∀ a, K.Hom (F.obj a) (G.obj a)
  natural : ∀ {a b} (f : J.Hom a b), K.mul (F.map f) (val b) = K.mul (val a) (G.map f)

namespace Change
variable (s : Change F G)

def node (F G : Fun J K) (a : J.Obj) : Nat → K.Obj
  | 0 => F.obj a
  | _+1 => G.obj a

def edge (f : J.Hom a b) : (i j : Nat) → i ≤ j → K.Hom (node F G a i) (node F G b j)
  | 0, 0, _ => F.map f
  | 0, _+1, _ => K.mul (s.val a) (G.map f)
  | _+1, 0, h => (Nat.not_succ_le_zero _ h).elim
  | _+1, _+1, _ => G.map f

theorem diag (a : J.Obj) (i : Nat) :
    s.edge (J.one a) i i (Nat.le_refl _) = K.one _ := by
  cases i
  · exact F.one _
  exact G.one _

theorem mul (f : J.Hom a b) (g : J.Hom b c) (i j k : Nat) (h : i ≤ j) (l : j ≤ k) :
    K.mul (s.edge f i j h) (s.edge g j k l) = s.edge (J.mul f g) i k (Nat.le_trans h l) := by
  cases i <;> cases j <;> cases k <;> try contradiction
  · exact (F.mul f g).symm
  · simp only [edge,G.mul]
    erw [← K.assoc,s.natural,K.assoc]
    rfl
  · simp only [edge,G.mul]
    exact K.assoc _ _ _
  exact (G.mul f g).symm

def switch (p : String J n) (t : Arrow n 1) : String K n where
  obj i hi := node F G (p.obj i hi) (t.atV i hi)
  hom i j u v := s.edge (p.hom i j u v) _ _ (t.mono _ _ _ _ u)
  unit i hi := by rw [p.unit]; exact s.diag _ _
  comp _ _ _ _ _ _ := by rw [s.mul,p.comp]

theorem start (p : String J n) : s.switch p (Cylinder.const 0 n) = p.post F := rfl
theorem finish (p : String J n) : s.switch p (Cylinder.const 1 n) = p.post G := rfl

theorem res (p : String J n) (t : Arrow n 1) (u : Arrow m n) :
    s.switch (p.res u) (u.comp t) = (s.switch p t).res u := rfl

end Change
end WeakUnits.Bar
