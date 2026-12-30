module
public import Geometry.LocalizedCompositionSquare
public import WeakUnits.AutomaticFourUnits

@[expose] public section

/-! # Recognition of Dwyer–Kan equivalences without markedness hypotheses -/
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

theorem pointwise_inverted (c : Outer.CompleteSegal M) (d : Outer.CompleteSegal N)
    (u : Transform M N) : Realization.Pointwise u ↔ Inverted c d u := by
  rw [inverse_iff]
  exact ⟨fun v => ⟨RealizedProduct.inverse c.fibrant.injective d.fibrant.injective v⟩,
    fun ⟨b⟩ => Coherent.pointwise b⟩

theorem cell_dk {X : Tower w S n} {Y : Tower w T n} {u : Strict q X Y}
    (r : X.Recursive) (s : Y.Recursive) :
    u.cellDK ↔ ∃ b : u.Marked, ∀ i,
      Inverted (X.complete i) (Y.complete (q.map i)) (b.action i) := by
  rw [Strict.cells_iff_realized r s]
  exact exists_congr fun b => forall_congr' fun i => pointwise_inverted _ _ (b.action i)

open FourNerve (tower strict)

theorem four_weak {L K : Four.{0}} {u : StrictMap L K}
    (c : FourNerve.Recursive L) (d : FourNerve.Recursive K) :
    StrictMap.Weak u ↔ ∃ b : (strict u).Marked,
      Inverted ((tower L).complete .unit) ((tower K).complete .unit) (b.action .unit) := by
  rw [FourNerve.weak_iff_marked_equivalence c d]
  exact exists_congr fun b => pointwise_inverted _ _ (b.action .unit)

end
end WeakUnits.Geometry.Units.Local
