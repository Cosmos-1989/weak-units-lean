module
public import WeakUnits.GlobalFullSubcategories

@[expose] public section

/-! # Enlarging the weak equivalences while preserving comparisons by the original ones -/
namespace WeakUnits.Theta.Direct.Grid
open Ordinary (Relative RelFun Change Zigzag)
noncomputable section
variable {C D : Relative.{1,0}}

/-- Only cancellation against the original weak equivalences is required. -/
structure Enlargement (C : Relative.{1,0}) where
  test : ∀ {a b : C.Obj}, C.Hom a b → Prop
  contains : ∀ {a b} {f : C.Hom a b}, C.weak f → test f
  pre : ∀ {a b c} {f : C.Hom a b} {g : C.Hom b c},
    C.weak f → (test (C.mul f g) ↔ test g)
  post : ∀ {a b c} {f : C.Hom a b} {g : C.Hom b c},
    C.weak g → (test (C.mul f g) ↔ test f)

namespace Enlargement
variable (P : Enlargement C) (Q : Enlargement D)
variable {F G : RelFun C D}

def enlarged : Relative.{1,0} := ⟨C.toCategory,@P.test⟩

def Preserves (F : RelFun C D) : Prop :=
  ∀ {a b} (f : C.Hom a b), P.test f → Q.test (F.map f)

def lift (F : RelFun C D) (r : Preserves P Q F) : RelFun P.enlarged Q.enlarged :=
  ⟨F.toFun,@r⟩

theorem along (p : Zigzag F G) {a b} (f : C.Hom a b) :
    Q.test (F.map f) ↔ Q.test (G.map f) := by
  induction p with
  | refl => exact Iff.rfl
  | step c =>
    exact (Q.post (f := _) (c.weak b)).symm.trans
      ((iff_of_eq (congrArg Q.test (c.natural f))).trans (Q.pre (c.weak a)))
  | rev _ t => exact t.symm
  | join _ _ t u => exact t.trans u

theorem follows (p : Zigzag F G) (r : Preserves P Q F) : Preserves P Q G :=
  fun f h => (Q.along p f).mp (r f h)

end Enlargement

end
end WeakUnits.Theta.Direct.Grid
