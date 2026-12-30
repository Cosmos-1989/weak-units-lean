module
public import Geometry.LocalizedIdentityLaws
public import WeakUnits.TranslationNaturality

@[expose] public section

/-! # Natural multiplication on complete homs in the localized category -/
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
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {q : FaceMap S T} {F : Step q A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V} (e : p.Marked) (s : V.Recursive) (E : Binary h V (q.map a))
    {i j k : A.X a}
open Labels (arrowAt)
variable (r : U.Recursive)

open Coherent (multiply mapPair)

def onClass (c : Outer.CompleteSegal M) (d : Outer.CompleteSegal N) (u : Transform M N) :
    (intoHo (allTheta n)).obj (object c) ⟶ (intoHo (allTheta n)).obj (object d) :=
  (intoHo (allTheta n)).map (arrow c d u)

theorem onClass_comp {L : Pre (theta n)} (c : Outer.CompleteSegal M)
    (d : Outer.CompleteSegal N) (b : Outer.CompleteSegal L)
    (u : Transform M N) (v : Transform N L) :
    onClass c d u ≫ onClass d b v = onClass c b (u.thenMap v) :=
  ((intoHo (allTheta n)).map_comp (arrow c d u) (arrow d b v)).symm

theorem pair_complete (U : Tower w A.next n) (i j k : A.X a) :
    Outer.CompleteSegal ((H U i j).prod (H U j k)) :=
  Assembly.binary_complete (homComplete U i j) (homComplete U j k)

include r s in
theorem composition_natural (i j k : A.X a) :
    onClass (pair_complete U i j k) (homComplete U i k) (multiply D i j k) ≫
      onClass (homComplete U i k) (homComplete V (F.val a i) (F.val a k)) (e.action (bd i k)) =
    onClass (pair_complete U i j k) (pair_complete V (F.val a i) (F.val a j) (F.val a k))
        (mapPair e i j k) ≫
      onClass (pair_complete V (F.val a i) (F.val a j) (F.val a k))
        (homComplete V (F.val a i) (F.val a k))
        (multiply E (F.val a i) (F.val a j) (F.val a k)) := by
  erw [onClass_comp (pair_complete U i j k) (homComplete U i k)
    (homComplete V (F.val a i) (F.val a k)) (multiply D i j k) (e.action (bd i k)),onClass_comp]
  exact (local_eq _ _).mpr (Coherent.multiplication_natural D r e s E i j k)

end
end WeakUnits.Geometry.Units.Local
