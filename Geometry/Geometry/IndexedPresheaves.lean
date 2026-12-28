module
public import Geometry.NaturalExtensions
public import Geometry.InjectiveDiagrams
public import Geometry.OrdinaryCategories

@[expose] public section

/-! # Small diagrams of simplicial presheaves in the two descriptions -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
abbrev Index (J : Type) [Category.{0} J] := opposite (Categories.read J)

def parse (A : J ⥤ Full I) : Target (Index J) I where
  obj x := Sites.read (A.obj x)
  res f := readMap (A.map f)
  one := by
    intro x t k z
    exact congrArg (fun g => ((readMap g).val t).app (m := k) z) (A.map_id x)
  mul := by
    intro x y w t k i j z
    exact congrArg (fun g => ((readMap g).val t).app (m := k) z) (A.map_comp j i).symm

def write (R : Target (Index J) I) : J ⥤ Full I where
  obj x := simplicial (R.obj x)
  map f := transform (R.res f)
  map_id _ := read_injective (Transform.ext fun _ _ z => R.one z)
  map_comp f g := read_injective (Transform.ext fun _ _ z => (R.mul g f z).symm)

variable {A B D : J ⥤ Full I} {R S : Target (Index J) I}

def parseMap (p : A ⟶ B) : Change (parse A) (parse B) where
  val x := readMap (p.app x)
  natural := by
    intro x y t k f z
    exact congrArg (fun g => ((readMap g).val t).app (m := k) z) (p.naturality f)

def writeMap (p : Change R S) : write R ⟶ write S where
  app x := transform (p.val x)
  naturality _ _ f := read_injective (Transform.ext fun _ _ z => p.natural f z)

def fromWritten (R : Target (Index J) I) (A : J ⥤ Full I) :
    Change R (parse A) ≃ (write R ⟶ A) where
  toFun p := {
    app := fun x => Sites.target _ _ (p.val x)
    naturality := fun _ _ f => read_injective (Transform.ext fun _ _ z => p.natural f z)
  }
  invFun p := parseMap p
  left_inv p := by
    cases p
    rfl
  right_inv p := NatTrans.ext (funext fun x => read_injective rfl)

end
end WeakUnits.Geometry.Sites.Diagrams
