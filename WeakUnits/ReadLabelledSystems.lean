module
public import WeakUnits.IndexedSystemCounit

@[expose] public section

/-! # The functor of all labelled fibres, with no selection of representatives -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}
open Labels.System (faithful induced_identity induced_comp induced_iff)
variable {M N R : IndexedFamily B LocallyConstant}

theorem split_id (M : IndexedFamily B LocallyConstant) :
    splitMap (IndexedFamily.ident M) = System.ident (split M) := by
  apply faithful
  rw [induced_identity]
  exact IndexedFamily.Hom.ext rfl fun i => Transform.ext fun m n _ =>
    project_injective M i m n rfl

theorem split_comp (f : M.Hom N) (g : N.Hom R) :
    splitMap (IndexedFamily.compose f g) = System.comp (splitMap f) (splitMap g) := by
  apply faithful
  rw [induced_comp]
  exact IndexedFamily.Hom.ext rfl fun i => Transform.ext fun m n _ =>
    project_injective R i m n rfl

def read (B : Bases J C) : RelFun (systems B LocallyConstant) (labelled B) where
  obj := split
  map := splitMap
  one := split_id
  mul := split_comp
  weak f := (natural_test f).mp

theorem read_iff (f : M.Hom N) : System.Weak (splitMap f) ↔ IndexedFamily.Weak f :=
  (natural_test f).symm

def projection (B : Bases J C) (h : Rezk.Kan.MG.Ids J) :
    Ordinary.Change ((read B).follow (collect B)) (.identity (systems B LocallyConstant)) where
  val := forgetLabels
  weak := forget_weak h
  natural f := IndexedFamily.Hom.ext ((J.right f.base).trans (J.left f.base).symm)
    fun _ => rfl

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
