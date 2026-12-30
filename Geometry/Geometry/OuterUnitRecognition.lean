module
public import Geometry.RealizedOrdinaryArrows
public import WeakUnits.OrdinaryUnitPreservation

@[expose] public section

/-! # Detection of the outer marking by invertibility of images of identity classes -/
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
    (r : (step h A U).Recursive) (e : p.Marked)
    (s : (step h A' V).Recursive)
open Coherent.Classes (action markedOne)
open Coherent (image)

def endImage (a : B) (x : A.X a) :
    (⟨F.val a x⟩ : Trunc s (f.map a)) ⟶ ⟨F.val a x⟩ :=
  markedOne r e a x

theorem idempotent_image (a : B) (x : A.X a) :
    endImage r e s a x ≫ endImage r e s a x = endImage r e s a x :=
  Coherent.Classes.push_idempotent (exists_binary r a) r e s (exists_binary s _) x

theorem iso_image (a : B) (x : A.X a) :
    IsIso (endImage r e s a x) ↔ endImage r e s a x = 𝟙 _ := by
  constructor
  · intro v
    apply (cancel_mono (endImage r e s a x)).mp
    rw [idempotent_image,Category.id_comp]
  intro v
  rw [v]
  infer_instance

theorem outer_marks :
    (Strict.step (h := h) F p).Marked ↔ ∀ a (x : A.X a), IsIso (endImage r e s a x) := by
  simp only [iso_image]
  exact Coherent.Classes.step_iff r e s

theorem quasi_unital (a : B) (x : A.X a) (z : U.layer.X (bd x x))
    (v : WeakUnit (exists_binary r a) z) :
    IsIso (endImage r e s a x) ↔ WeakUnit (exists_binary s (f.map a)) (image p z) :=
  (iso_image r e s a x).trans (Coherent.Classes.push_test _ r e s _ x z v)

end
end WeakUnits.Geometry.Units.Local
