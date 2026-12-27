module
public import Geometry.FunctorCategoryCriterion

@[expose] public section

/-! # Intervals in a functor category and parameterized maps -/

namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
variable {K L P : SSet.{u}}

open MonoidalClosed
variable {f g : K ⟶ L} {s : L ⟶ K}

def pointIn (x : K _⦋0⦌) := (SSet.unitHomEquiv K).symm x

theorem evaluate_point (x : K _⦋0⦌) (t : K ⟶ L) :
    SSet.unitHomEquiv L (pointIn x ≫ t) = t.app _ x :=
  congrArg (t.app _) ((SSet.unitHomEquiv K).apply_symm_apply x)

def parameterize (h : interval ⊗ K ⟶ L) : interval ⟶ diagrams K L :=
  curry ((β_ K interval).hom ≫ h)

def family (h : interval ⟶ diagrams K L) : interval ⊗ K ⟶ L :=
  (β_ interval K).hom ≫ uncurry h

theorem parameterize_family (h : interval ⟶ diagrams K L) :
    parameterize (family h) = h := by
  unfold parameterize family
  rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]

theorem named_at (h : interval ⊗ K ⟶ L) (i : Fin 2) :
    (mapHomotopyCategory (parameterize h)).obj (HomotopyCategory.mk (bit i)) =
      named (atBit K i ≫ h) := by
  have e : pointIn (bit i) ≫ parameterize h = curry' (atBit K i ≫ h) := by
    unfold parameterize curry'
    rw [← curry_natural_left,← Category.assoc,← Category.assoc]
    rfl
  exact congrArg (fun t => HomotopyCategory.mk (SSet.unitHomEquiv (diagrams K L) t)) e

theorem Related.same (e : Related f g) : Same f g := by
  obtain ⟨h,rfl,rfl⟩ := e
  exact ⟨eqToIso (named_at h 0).symm ≪≫
    (mapHomotopyCategory (parameterize h)).mapIso (bitIso 0 1) ≪≫ eqToIso (named_at h 1)⟩

theorem family_at (h : interval ⟶ diagrams K L) (i : Fin 2)
    (e : (mapHomotopyCategory h).obj (HomotopyCategory.mk (bit i)) = named f) :
    atBit K i ≫ family h = f := by
  apply (objectOfMap K L).injective
  exact (named_at (family h) i).symm.trans (by rw [parameterize_family]; exact e)

end
end WeakUnits.Geometry.SimplicialHo
