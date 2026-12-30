module
public import Geometry.GridModels
public import Geometry.LargeDiagrams
public import Mathlib.CategoryTheory.Functor.Currying

@[expose] public section

/-! # Multisimplicial sets as simplicial objects in multisimplicial sets -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}

abbrev Outer (n : ℕ) := SimplicialObject (Rows n)
abbrev Index (n : ℕ) := SimplexCategoryᵒᵖ × (Axis n)ᵒᵖ

def separate (n : ℕ) : (Axis (n+1))ᵒᵖ ⥤ Index n where
  obj p := (op ⦋p.unop.1⦌,op p.unop.2)
  map f := (Large.simplex f.unop.1).op ×ₘ Quiver.Hom.op f.unop.2
  map_id _ := rfl
  map_comp _ _ := rfl

def bundle (n : ℕ) : Index n ⥤ (Axis (n+1))ᵒᵖ where
  obj p := op (p.1.unop.len,p.2.unop)
  map f := Quiver.Hom.op (Large.delta f.1.unop,f.2.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem together (n : ℕ) : separate n ⋙ bundle n = 𝟭 _ := rfl

theorem apart (n : ℕ) : bundle n ⋙ separate n = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro p q f
  change (Large.simplex (Large.delta f.1.unop)).op ×ₘ f.2 = 𝟙 p ≫ f ≫ 𝟙 q
  rw [Large.simplex_delta,Category.id_comp,Category.comp_id]
  rfl

def flatten (n : ℕ) : Outer n ⥤ Rows (n+1) :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (separate n)

def layers (n : ℕ) : Rows (n+1) ⥤ Outer n :=
  (Functor.whiskeringLeft _ _ _).obj (bundle n) ⋙ Functor.curry

theorem flatten_layers (A : Rows (n+1)) : (flatten n).obj ((layers n).obj A) = A := by
  change separate n ⋙ Functor.uncurry.obj (Functor.curry.obj (bundle n ⋙ A)) = A
  rw [Functor.uncurry_obj_curry_obj,← Functor.assoc,together,Functor.id_comp]

theorem layers_flatten (A : Outer n) : (layers n).obj ((flatten n).obj A) = A := by
  change Functor.curry.obj (bundle n ⋙ separate n ⋙ Functor.uncurry.obj A) = A
  rw [← Functor.assoc,apart,Functor.id_comp,Functor.curry_obj_uncurry_obj]

/-- The concrete degree m row uses all inner operators. -/
theorem layer_at (A : Rows (n+1)) (m : ℕ) :
    expand (((layers n).obj A).obj (op ⦋m⦌)) = layer (expand A) m := rfl

end
end WeakUnits.Geometry.Multi.Iteration
