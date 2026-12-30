module
public import Geometry.MarkedMappingFunctors

@[expose] public section

/-! # The restriction maps and the factorization of the rectangular comparison as natural transformations -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}

def strictToDerived (n : ℕ) : labels n ⟶ positive n where
  app a := derived (marks a) (value a)
  naturality _ _ f := congrArg Geometry.arrow (PureSite.strict_coherent (input f) (output f))

def toPure (n : ℕ) : positive n ⟶ onPure n where
  app a := forget (marks a) (value a)
  naturality _ _ f := congrArg Geometry.arrow (PureSite.coherent_pure (input f) (output f))

def toRectangles (n : ℕ) : onPure n ⟶ onRows n where
  app a := rows (marks a) (value a)
  naturality _ _ f := congrArg Geometry.arrow (PureSite.pure_rows (input f) (output f))

def toPositive (n : ℕ) : mappings n ⟶ positive n :=
  projection n ≫ strictToDerived n

def directly (n : ℕ) : labels n ⟶ onRows n where
  app a := rectangular (marks a) (value a)
  naturality a b f := by
    rw [← factors,← factors]
    exact (strictToDerived n ≫ toPure n ≫ toRectangles n).naturality f

theorem triangle (n : ℕ) :
    strictToDerived n ≫ toPure n ≫ toRectangles n = directly n :=
  NatTrans.ext (funext fun a => factors (marks a) (value a))

theorem commutes (n : ℕ) :
    toPositive n ≫ toPure n ≫ toRectangles n = projection n ≫ directly n := by
  rw [toPositive,Category.assoc,triangle]

theorem comparisons (a : Pairs n) : Compared (marks a) (value a) :=
  compare _ a.2.property

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
