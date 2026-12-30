module
public import Geometry.LayerSegalCriterion

@[expose] public section

/-! # Recovering simplicial objects in the preceding Tamsamani category -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer
variable {A B : Rows (n+1)}

abbrev Models (n : ℕ) := (admissible n).FullSubcategory
abbrev Nested (n : ℕ) := SimplicialObject (Models n)

def forget (n : ℕ) : Nested n ⥤ Outer n :=
  (Functor.whiskeringRight _ _ _).obj (admissible n).ι

def assemble (n : ℕ) : Nested n ⥤ Rows (n+1) :=
  forget n ⋙ flatten n

theorem unfold_level (U : Nested n) (m : ℕ) :
    ((layers n).obj ((assemble n).obj U)).obj (op ⦋m⦌) = (U.obj (op ⦋m⦌)).obj := by
  change ((layers n).obj ((flatten n).obj ((forget n).obj U))).obj _ = _
  rw [layers_flatten]
  rfl

theorem admissible_levels (U : Nested n) (m : ℕ) :
    admissible n (((layers n).obj ((assemble n).obj U)).obj (op ⦋m⦌)) := by
  rw [unfold_level]
  exact (U.obj _).property

def decompose (A : Models (n+1)) : Nested n :=
  (admissible n).lift ((layers n).obj A.obj) (fun m => (inner A.property).each m.unop.len)

theorem recover (A : Models (n+1)) : (assemble n).obj (decompose A) = A.obj :=
  flatten_layers A.obj

theorem forget_inj : Function.Injective (forget n).obj := by
  intro U V h
  let lift : ∀ u : Outer n, (∀ m, admissible n (u.obj m)) → Nested n :=
    fun u h => (admissible n).lift u h
  have w (u : Outer n) (e : u = (forget n).obj V) (g : ∀ m, admissible n (u.obj m)) :
      lift u g = V := by
    subst u
    rfl
  exact w _ h (fun m => (U.obj m).property)

theorem assemble_inj : Function.Injective (assemble n).obj :=
  (regroup n).objEquiv.injective.comp forget_inj

instance (n : ℕ) : (assemble n).Full := by
  change (forget n ⋙ (regroup n).functor).Full
  unfold forget
  infer_instance

instance (n : ℕ) : (assemble n).Faithful := by
  change (forget n ⋙ (regroup n).functor).Faithful
  unfold forget
  infer_instance

/-- The argument of the Segal test is an actual simplicial object of
the previous category. Its individual rows need no further tests. -/
def GoodRows (n : ℕ) : ObjectProperty (Nested n) := fun U =>
  ∃ h : Inner ((assemble n).obj U), ∀ m : ℕ, maps n (h.comparison m)

theorem good_iff (U : Nested n) :
    GoodRows n U ↔ admissible (n+1) ((assemble n).obj U) :=
  (rows_iff _).symm

def recursive (n : ℕ) : (GoodRows n).FullSubcategory ⥤ Models (n+1) :=
  (admissible (n+1)).lift ((GoodRows n).ι ⋙ assemble n) (fun U => (good_iff U.obj).mp U.property)

instance (n : ℕ) : (recursive n).IsIso where
  bijective_obj := by
    refine ⟨fun _ _ h => ObjectProperty.FullSubcategory.ext
      (assemble_inj (congrArg (fun a : Models (n+1) => a.obj) h)),?_⟩
    intro A
    have h : GoodRows n (decompose A) := (good_iff _).mpr (by rw [recover]; exact A.property)
    exact ⟨⟨decompose A,h⟩,ObjectProperty.FullSubcategory.ext (recover A)⟩
  full := by unfold recursive; infer_instance
  faithful := by unfold recursive; infer_instance

end
end WeakUnits.Geometry.Multi.Iteration
