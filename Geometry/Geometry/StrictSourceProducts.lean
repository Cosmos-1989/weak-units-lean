module
public import Geometry.LocalizedPoint
public import WeakUnits.StrictSourceComparison
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

@[expose] public section

/-! # Finite products in the strict globular source -/
namespace WeakUnits.Geometry.StrictProducts
open CategoryTheory Limits Categories Cells.Native
open Cells.Native.Globular.Products
noncomputable section
variable {n : ℕ}
abbrev Source (n : ℕ) := Base (Globular.source n)

variable (X Y : Source n)
def obj : Source n := ⟨binary X.val Y.val⟩

def fan : BinaryFan X Y :=
  BinaryFan.mk (P := obj X Y) (first X.val Y.val) (second X.val Y.val)

def limitFan : IsLimit (fan X Y) :=
  BinaryFan.isLimitMk (fun c => pair c.fst c.snd)
    (fun c => (projections c.fst c.snd).1) (fun c => (projections c.fst c.snd).2)
    (fun c u e f => Globular.Products.ext u _ (e.trans (projections c.fst c.snd).1.symm)
      (f.trans (projections c.fst c.snd).2.symm))

theorem binary_products (n : ℕ) : HasBinaryProducts (Source n) :=
  by
    let : ∀ {X Y : Source n}, HasLimit (Limits.pair X Y) :=
      fun {X Y} => ⟨⟨fan X Y, limitFan X Y⟩⟩
    exact hasBinaryProducts_of_hasLimit_pair (Source n)

theorem finite_products (n : ℕ) : HasFiniteProducts (Source n) := by
  let := binary_products n
  let : HasTerminal (Source n) := (Terminal.isTerminal n).hasTerminal
  exact hasFiniteProducts_of_has_binary_and_terminal

theorem equivalences {X Y Z W : Source n} (u : X ⟶ Z) (v : Y ⟶ W)
    (e : weak (Globular.source n) u) (d : weak (Globular.source n) v) :
    weak (Globular.source n) (X := obj X Y) (Y := obj Z W) (onArrows u v) :=
  Globular.Products.weak u v e d

end
end WeakUnits.Geometry.StrictProducts
