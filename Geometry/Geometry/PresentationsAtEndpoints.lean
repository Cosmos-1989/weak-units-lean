module
public import Geometry.SpanDetection
public import Geometry.ChosenWords
public import Geometry.RealizedMappingSpaces

@[expose] public section

/-! # Chosen localization models compared directly with presheaf mapping spaces -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
open SegalFibre (Detected liftSmall lift_detected lift_components across_components)
open Joyal.Marked (IsLocalization)
open Rectangular (edgeAt edgeClasses)
open SSet (π₀ mapπ₀)
open Large (upSet raiseComponents)
open Sites (Presented Mapping)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]
variable {X : SSet.{1}} {i : original C ⟶ X} {I : Theta.Cat}
variable {P : Presented I} {F : RelFun C (Sites.models P.models)}

abbrev RealizedSpace (F : RelFun C (Sites.models P.models)) (x y : C.Obj) :=
  upSet (Mapping (F.obj x).obj (F.obj y).obj)

variable {p : ∀ x y : C.Obj, HomSpace x y ⟶ imageSpace i x y}
    {r : ∀ x y : C.Obj, imageSpace i x y ⟶ RealizedSpace F x y}

/-- The comparison in a chosen localization is specified by a homotopy
with the map computed on the classifying diagram. -/
structure AtEndpoints (P : Presented I) (F : RelFun C (Sites.models P.models))
    (p : ∀ x y : C.Obj, HomSpace x y ⟶ imageSpace i x y)
    (r : ∀ x y : C.Obj, imageSpace i x y ⟶ RealizedSpace F x y) : Prop where
  detects : ∀ x y, Detected (r x y)
  agrees : ∀ x y, Large.Path (P.toMapping F x y) (p x y ≫ r x y)

theorem choose_endpoints {a : IsLocalization (marked C) i} (h : Reads a p)
    (b : P.Computes F) : ∃ r, AtEndpoints P F p r := by
  have v := fun x y => (h.comparison x y).across (b.equivalence x y)
  exact ⟨fun x y => (v x y).choose, fun x y => (v x y).choose_spec.1,
    fun x y => (v x y).choose_spec.2⟩

theorem AtEndpoints.unique {a : IsLocalization (marked C) i} (h : Reads a p)
    (e : AtEndpoints P F p r) {s} (d : AtEndpoints P F p s) (x y : C.Obj) :
    Large.Path (r x y) (s x y) :=
  (h.comparison x y).unique (e.agrees x y) (d.agrees x y)

theorem AtEndpoints.generators (e : AtEndpoints P F p r) {x y : C.Obj} (f : C.Hom x y) :
    mapπ₀ (r x y) (π₀.mk ((p x y).app (op ⦋0⦌) (originalVertex (C := C) f))) =
      raiseComponents _ (Sites.component (F.map f).hom) := by
  rw [← SSet.mapπ₀_mk,across_components (e.agrees x y),SSet.mapπ₀_mk,P.vertex_exact]
  rfl

theorem AtEndpoints.words (e : AtEndpoints P F p r) (d : Ordinary.FullyFaithful F.induced)
    (x y : C.Obj) (w : C.loc.Hom x y) :
    mapπ₀ (r x y) (mapπ₀ (p x y) (wordComponents x y w)) =
      raiseComponents _ (P.sourceWords d x y w) := by
  rw [across_components (e.agrees x y),P.toMapping_components d,P.source_components_words]

end
end WeakUnits.Geometry.Localization
