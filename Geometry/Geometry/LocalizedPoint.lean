module
public import Geometry.TerminalLocalization
public import Geometry.OrdinaryCategories
public import WeakUnits.PointEvaluation
public import WeakUnits.WalkingProjection

@[expose] public section

/-! # The walking point represents selectors and becomes terminal in every ordinary localization -/

namespace WeakUnits.Geometry.Terminal
open CategoryTheory Limits Categories Cells.Native
open Cells.Native.J
noncomputable section
universe w z
variable {D : Type w} [Category.{z} D]

abbrev Strict (m : ℕ) := Base (Globular.source m)

def one (m : ℕ) : Strict m := ⟨J.singleton m⟩
def point (m : ℕ) : Strict m := ⟨J.walking m⟩

def isTerminal (m : ℕ) : IsTerminal (one m) :=
  IsTerminal.ofUniqueHom (fun X => terminalArrow X.val)
    (fun X f => terminal_unique X.val f)

def projection (m : ℕ) : point m ⟶ one m := terminalArrow (walking m)

theorem projection_weak (m : ℕ) : weak (Globular.source m) (projection m) := walking_weak m

def localizedPoint (m : ℕ) (L : Strict m ⥤ D) [L.IsLocalization (weak (Globular.source m))] :
    IsTerminal (L.obj (point m)) :=
  localized_of_weak L _ (isTerminal m) (projection m) (projection_weak m)

variable {m : ℕ}

def selectors (X : Strict m) : (point m ⟶ X) ≃ Total (m := m) X.val where
  toFun := split
  invFun := merge
  left_inv := J.merge_split
  right_inv := J.split_merge

def value {X : Strict m} (f : point m ⟶ X) : Obj (m := m) X.val := atPoint f

theorem value_onto (b : m ≤ 3) (X : Strict m) : Function.Surjective (value (X := X)) :=
  fun x => ⟨J.select b X.val x,J.selects b X.val x _⟩

theorem composition {X Y : Strict m} (f : point m ⟶ X) (g : X ⟶ Y) :
    value (f ≫ g) = (Tower.Coord.head (Globular.Arrow.read (X := X.val) (Y := Y.val) g)).val
      () (value f) :=
  natural_value f g

end
end WeakUnits.Geometry.Terminal
