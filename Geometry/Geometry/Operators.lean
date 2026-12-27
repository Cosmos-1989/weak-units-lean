module
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import WeakUnits.Pasting

@[expose] public section

/-! # Comparison with the Mathlib simplex category -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

variable {m n k : ℕ}

/-- The simplex operators of the word and presheaf models are the
ordinary order-preserving maps of nonempty finite ordinals. -/
def simplexHom (f : Pasting.Arrow m n) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => ⟨f.atV i.val (Nat.le_of_lt_succ i.isLt),
      Nat.lt_succ_of_le (f.bound _ _)⟩,fun _ _ e => f.mono _ _ _ _ e⟩

def operator {a b : SimplexCategory} (f : a ⟶ b) : Pasting.Arrow a.len b.len where
  atV i h := (f.toOrderHom ⟨i,Nat.lt_succ_of_le h⟩).val
  bound i h := Nat.le_of_lt_succ (f.toOrderHom ⟨i,Nat.lt_succ_of_le h⟩).isLt
  mono _ _ _ _ e := f.toOrderHom.monotone (show (_ : Fin (a.len + 1)) ≤ _ from e)

@[simp] theorem operator_simplexHom (f : Pasting.Arrow m n) : operator (simplexHom f) = f :=
  Pasting.Arrow.ext fun _ _ => rfl

@[simp] theorem simplexHom_operator {a b : SimplexCategory} (f : a ⟶ b) :
    simplexHom (operator f) = f :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

theorem operator_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    operator (f ≫ g) = (operator f).comp (operator g) := Pasting.Arrow.ext fun _ _ => rfl

theorem simplexHom_comp (f : Pasting.Arrow m n) (g : Pasting.Arrow n k) :
    simplexHom (f.comp g) = simplexHom f ≫ simplexHom g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

def diagram (X : Pasting.Simp) : SSet.{0} where
  obj a := X.obj a.unop.len
  map f := ↾fun x => X.act (operator f.unop) x
  map_id _ := by ext x; exact X.ident _
  map_comp f g := by ext x; exact (X.comp (operator g.unop) (operator f.unop) x).symm

def fromSet (X : SSet.{0}) : Pasting.Simp where
  obj n := X _⦋n⦌
  act f x := X.map (simplexHom f).op x
  ident x := by
    change X.map (𝟙 _) x = _
    rw [X.map_id]; rfl
  comp f g x := by
    rw [simplexHom_comp,op_comp,Functor.map_comp]
    rfl

end
end WeakUnits.Geometry
