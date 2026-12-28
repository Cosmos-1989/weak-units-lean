module
public import Geometry.QuasiTerminalLocalization
public import Geometry.LocalizedPoint
public import Geometry.DirectQuasiMapping
public import WeakUnits.CellSourceComparison

@[expose] public section

/-! # Terminality of the walking point after infinity-categorical localization -/

namespace WeakUnits.Geometry.Terminal
open CategoryTheory Opposite Limits Categories Cells.Native Bisimplicial
open WeakUnits.Geometry.Localization (quasi quasiUnit original HomSpace quasiMaps marked imageObject)
open WeakUnits.Geometry.Localization.TerminalPrism (IsTerminalVertex)
open scoped Simplicial
noncomputable section
variable {T : SSet.{1}}

scoped instance strictWeak (m : ℕ) : (weak (Globular.source m)).IsMultiplicative :=
  Strings.multiplicative (CellModel.recursive_laws m) (Globular.identities m)

/-- The image of the walking point is terminal in every quasicategorical
localization of the strict relative category in its own dimension. -/
theorem walking_terminal (m : ℕ) (i : original (Globular.source m) ⟶ T)
    (d : Joyal.Marked.IsLocalization (marked (Globular.source m)) i) :
    IsTerminalVertex T (imageObject i (point m)) :=
  Localization.terminal_of_weak (C := Globular.source m) (isTerminal m)
    (projection m) (projection_weak m) i d

theorem walking_maps (m : ℕ) (i : original (Globular.source m) ⟶ T)
    (d : Joyal.Marked.IsLocalization (marked (Globular.source m)) i) (x : T _⦋0⦌) :
    SSet.KanComplex (Rectangular.MappingSpace T x (imageObject i (point m))) ∧
    SegalFibre.Detected (Localization.TerminalPrism.forget
      (Rectangular.MappingSpace T x (imageObject i (point m)))) ∧
    ContractibleSpace (SegalFibre.geom (Rectangular.MappingSpace T x (imageObject i (point m)))) :=
  Localization.localized_incoming (C := Globular.source m) (isTerminal m)
    (projection m) (projection_weak m) i d x

theorem realized_to_point {m : ℕ} (x : Strict m) :
    ContractibleSpace (SegalFibre.geom
      (HomSpace (C := Globular.source m) x.val (point m).val)) := by
  let C := Globular.source m
  have v := walking_maps m (quasiUnit C) (Localization.isLocalization C)
    (Localization.quasiVertex (C := C) x.val)
  have : ContractibleSpace (SegalFibre.geom (quasiMaps (C := C) x.val (point m).val)) := v.2.2
  obtain ⟨e,_⟩ := (Localization.readMapping_detected (C := C) x.val (point m).val).realized
  exact e.contractibleSpace

end
end WeakUnits.Geometry.Terminal
