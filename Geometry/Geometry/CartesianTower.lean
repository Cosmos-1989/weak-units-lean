module
public import Geometry.OrdinaryCategories
public import WeakUnits.IteratedEnrichment
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

@[expose] public section

/-! # Products and units in the categories of strict unital n-categories -/
namespace WeakUnits.Geometry.Unital
open CategoryTheory Limits Categories StrictTower
noncomputable section
variable (V : StrictTower.Cartesian)

abbrev Base (V : StrictTower.Cartesian) := Object V.toCategory

abbrev StrictCat (n : ℕ) := Base (StrictTower.strict n)

/-- The one-object category, with terminal hom object recursively. -/
def terminal : Base V := ⟨V.pt⟩

def terminalLimit : IsTerminal (terminal V) :=
  IsTerminal.ofUniqueHom (fun X => V.bang X.val) (fun _ f => V.unique f)

variable {V} (X Y : Base V)

def fan : BinaryFan X Y :=
  BinaryFan.mk (P := (⟨V.pair X.val Y.val⟩ : Base V))
    (V.fst X.val Y.val) (V.snd X.val Y.val)

def productLimit : IsLimit (fan X Y) :=
  BinaryFan.isLimitMk (fun c => V.join c.fst c.snd) (fun _ => V.first _ _)
    (fun _ => V.second _ _) fun _ _ h k =>
    V.detect (h.trans (V.first _ _).symm) (k.trans (V.second _ _).symm)

end
end WeakUnits.Geometry.Unital
