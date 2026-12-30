module
public import Geometry.RealizedOrdinaryTest

@[expose] public section

/-! # Path components as ordinary arrows, with composition and units on the specified vertices -/
namespace WeakUnits.Geometry.Units.Local
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells Cells.Native Cells.Native.Tower Cells.Native.Tower.Coord
open Cells.Native.Tower.Tensor
open Categories (Base weak)
open Sites (simplicial transform pointwise_fibrant)
open Sites.Presented (completeTheta allTheta)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (quasi quasiUnit intoHo exact_marks iso_edge saturated_presheaves)
variable {n : ℕ} {M N : Pre (theta n)}
variable {B : Type} {d w : ℕ} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
open Coherent (H)
open Coherent.Classes (category induced product identity)
open ComponentsOfSpace (labels homeomorphism)
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {f : FaceMap S T} {F : Step f A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V}
    (r : (step h A U).Recursive) (e : (Strict.step (h := h) F p).Marked)
    (s : (step h A' V).Recursive)

variable {i j k : A.X a}

def arrows (i j : A.X a) :
    ZerothHomotopy (space (spaceAt U i j)) ≃ ((⟨i⟩ : Trunc r a) ⟶ ⟨j⟩) :=
  (homeomorphism (spaceAt U i j)).toEquiv

theorem arrows_vertex (u : (spaceAt U i j).obj 0) :
    arrows r i j (ZerothHomotopy.mk (Geometry.vertex _ u)) = (spaceAt U i j).cls u :=
  ComponentsOfSpace.at_vertex u

theorem arrows_comp (u : (spaceAt U i j).obj 0) (v : (spaceAt U j k).obj 0) :
    arrows r i j (ZerothHomotopy.mk (Geometry.vertex _ u)) ≫
      arrows r j k (ZerothHomotopy.mk (Geometry.vertex _ v)) =
    arrows r i k (ZerothHomotopy.mk (Geometry.vertex _
      (((Coherent.multiply (exists_binary r a) i j k).val (theta n).pt).app (u,v)))) := by
  rw [arrows_vertex,arrows_vertex,arrows_vertex]
  rfl

theorem arrows_unit (z : U.layer.X (bd i i)) :
    arrows r i i (ZerothHomotopy.mk (Geometry.vertex _ (Tensor.vertex U z))) =
      𝟙 (⟨i⟩ : Trunc r a) ↔ UnitCell h U z := by
  erw [arrows_vertex r (i := i) (j := i) (Tensor.vertex U z)]
  exact Coherent.Classes.is_unit (exists_binary r a) r z

theorem arrows_natural (x : ZerothHomotopy (space (spaceAt U i j))) :
    (ordinary r e s a).map (arrows r i j x) =
    arrows s (F.val a i) (F.val a j) (ComponentsOfSpace.induced
      (((Strict.inner e).action (bd i j)).val (theta n).pt) x) :=
  (ComponentsOfSpace.natural (((Strict.inner e).action (bd i j)).val (theta n).pt) x).symm

end
end WeakUnits.Geometry.Units.Local
