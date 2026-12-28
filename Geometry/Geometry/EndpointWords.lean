module
public import Geometry.PresentationsAtEndpoints

@[expose] public section

/-! # Strict edges and ordinary zigzags computed in a chosen localization -/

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

variable (a : IsLocalization (marked C) i)

/-- The actual edge of the localized nerve, viewed in the endpoint fibre. -/
def imageArrow {x y : C.Obj} (f : C.Hom x y) : (imageSpace i x y) _⦋0⦌ :=
  (Rectangular.pairEdge (X := X) (imageVertex i x) (imageVertex i y)).symm
    ((CategoryTheory.nerve.edgeMk (C := Base C) (x := ⟨x⟩) (y := ⟨y⟩) f).map i)

/-- The component specified by an ordinary localization word, without
reference to the intermediate complete Segal model. -/
def imageWord {x y : C.Obj} (w : C.loc.Hom x y) : π₀ (imageSpace i x y) :=
  (@edgeClasses X a.target (imageVertex i x) (imageVertex i y)).symm
    ((chosenWords a).map (X := ⟨x⟩) (Y := ⟨y⟩) w)

variable {a} {p : ∀ x y : C.Obj, HomSpace x y ⟶ imageSpace i x y}
    {r : ∀ x y : C.Obj, imageSpace i x y ⟶ RealizedSpace F x y}

theorem Reads.edge (h : Reads a p) {x y : C.Obj} (f : C.Hom x y) :
    (p x y).app (op ⦋0⦌) (originalVertex (C := C) f) = imageArrow (i := i) f :=
  (Equiv.eq_symm_apply _).mpr (h.generator f)

theorem Reads.word (h : Reads a p) {x y : C.Obj} (w : C.loc.Hom x y) :
    mapπ₀ (p x y) (wordComponents x y w) = imageWord a w :=
  (Equiv.eq_symm_apply _).mpr (h.words x y w)

theorem AtEndpoints.image_arrow (e : AtEndpoints P F p r) (h : Reads a p)
    {x y : C.Obj} (f : C.Hom x y) :
    mapπ₀ (r x y) (π₀.mk (imageArrow (i := i) f)) =
      raiseComponents _ (Sites.component (F.map f).hom) := by
  rw [← h.edge f,e.generators]

theorem AtEndpoints.image_word (e : AtEndpoints P F p r) (h : Reads a p)
    (d : Ordinary.FullyFaithful F.induced) {x y : C.Obj} (w : C.loc.Hom x y) :
    mapπ₀ (r x y) (imageWord a w) = raiseComponents _ (P.sourceWords d x y w) := by
  rw [← h.word w,e.words d]

theorem imageWord_bijective (a : IsLocalization (marked C) i) (x y : C.Obj) :
    Function.Bijective (imageWord a (x := x) (y := y)) := by
  obtain ⟨p,h⟩ := reads_in_any_model a
  have k : imageWord a (x := x) (y := y) = mapπ₀ (p x y) ∘ (wordComponents x y) :=
    funext fun w => (h.word w).symm
  rw [k]
  exact (h.comparison x y).simplicial.comp (wordComponents x y).bijective

end
end WeakUnits.Geometry.Localization
