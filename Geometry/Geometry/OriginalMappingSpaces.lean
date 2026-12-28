module
public import Geometry.EnrichedLocalization
public import Geometry.LocalizedMappingSpaces
public import WeakUnits.OriginalMappingEquivalence

@[expose] public section

/-! # Presheaf mapping complexes present the actual localized mapping spaces -/
namespace WeakUnits.Geometry.Localization.Enrichment
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
variable {C : Theta.Cat} {M : Theta.Pre C → Prop}
    {X Y : (diagrams M).Obj}


open TupleFrame (enter leave)
open SegalFibre (Detected detect)
open Rezk.Kan.Enriched (asSpace)


scoped instance models_multiplicative (M : Theta.Pre C → Prop) :
    (Categories.weak (diagrams M)).IsMultiplicative :=
  Strings.multiplicative (Theory.model_laws M) (Theory.model_ids M)

/-- The underlying simplicial set is the original presheaf mapping
complex with its types raised one universe. -/
abbrev complex (X Y : (diagrams M).Obj) := Large.lifted (asSpace (X.val.maps Y.val))

def mapToLocalization (P : Theory M) (X Y : (diagrams M).Obj) :
    complex X Y ⟶ HomSpace (C := diagrams M) X Y :=
  Large.induced ((leave _).comp (Enriched.direct P (presents P) X Y))

theorem original_maps (P : Theory M) (X Y : (diagrams M).Obj) :
    Detected (mapToLocalization P X Y) := by
  have l : Invertible (leave (asSpace (X.val.maps Y.val))) := ⟨enter _,.refl _,.refl _⟩
  exact detect (l.comp (Enriched.direct_equivalence P (presents P) X Y))

theorem original_point (P : Theory M) (f : (diagrams M).Hom X Y) :
    ((mapToLocalization P X Y).app (op ⦋0⦌) (ULift.up f.plain)).val =
      (MG.localize (Theory.model_ids M)).app (p := MG.edge) (k := 0)
        (MG.segment (A := diagrams M) f) :=
  congrArg Subtype.val (Enriched.direct_point P (presents P) f)

theorem original_triangle (P : Theory M) (X Y : (diagrams M).Obj) :
    Homotopic ((Enriched.direct P (presents P) X Y).comp (onMaps P X Y))
      (Enriched.realizeMaps X Y) :=
  (Enriched.relative_triangle P (presents P) X Y).choose_spec.2.2

theorem all_tuples (P : Theory M) {m : ℕ} (a : Tamsamani.Tuple (Enriched.strings M) m) :
    Detected (SegalFibre.push (CSS.unit (Enriched.strings M)) a) :=
  SegalFibre.detect_string (Enriched.Full.dk P) a

end
end WeakUnits.Geometry.Localization.Enrichment
