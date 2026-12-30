module
public import Geometry.LocalizedWeakUnits
public import WeakUnits.MultiplicationChoices

@[expose] public section

/-! # Contractible choices of composition and independence in the localization -/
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
variable (D : Binary h U a)
open Coherent (H Choices)
open RealizedProduct (underlying fixed)

theorem contractible (i j k : A.X a) :
    ContractibleSpace (space (Choices D i j k)) :=
  acyclic_space (Coherent.acyclic D i j k)

theorem equivalent_edges (c : Outer.CompleteSegal M) (d : Outer.CompleteSegal N)
    {f g : Transform M N} (e : (M.maps N).cls f.plain = (M.maps N).cls g.plain) :
    Inverted c d f ↔ Inverted c d g := by
  rw [inverse_iff,inverse_iff]
  have a t := Rect.Direct.component (p := f) (q := g) e t
  exact ⟨fun ⟨b⟩ => ⟨RealizedProduct.inverse c.fibrant.injective d.fibrant.injective
    (fun t => Pasting.HEquiv.transport (a t) (Coherent.pointwise b t))⟩,
    fun ⟨b⟩ => ⟨RealizedProduct.inverse c.fibrant.injective d.fibrant.injective
      (fun t => Pasting.HEquiv.transport (a t).symm (Coherent.pointwise b t))⟩⟩

def insertLeft (U : Tower w A.next n) (p : U.layer.X (bd x x)) (y : A.X a) :
    Transform (H U x y) ((H U x x).prod (H U x y)) :=
  (fixed _ (Labels.entry U.marks (name U p))).pair (Transform.id _)

def insertRight (U : Tower w A.next n) (p : U.layer.X (bd x x)) (y : A.X a) :
    Transform (H U y x) ((H U y x).prod (H U x x)) :=
  (Transform.id _).pair (fixed _ (Labels.entry U.marks (name U p)))

theorem left_iff (p : U.layer.X (bd x x)) (y : A.X a) (z : (Choices D x x y).obj 0) :
    Inverted (homComplete U x y) (homComplete U x y)
      ((insertLeft U p y).thenMap (underlying z)) ↔
    Inverted (homComplete U x y) (homComplete U x y) (Coherent.left D p y) :=
  equivalent_edges _ _ (Coherent.restricts D _ _ _ z (insertLeft U p y))

theorem right_iff (p : U.layer.X (bd x x)) (y : A.X a) (z : (Choices D y x x).obj 0) :
    Inverted (homComplete U y x) (homComplete U y x)
      ((insertRight U p y).thenMap (underlying z)) ↔
    Inverted (homComplete U y x) (homComplete U y x) (Coherent.right D p y) :=
  equivalent_edges _ _ (Coherent.restricts D _ _ _ z (insertRight U p y))

end
end WeakUnits.Geometry.Units.Local
