module
public import WeakUnits.AntichainOperations
public import WeakUnits.AntichainLetters
public import WeakUnits.AntichainIdentities

@[expose] public section

/-! # The free positive two-category of antichain event orders -/

namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary Incidence Cube Axis Construction

variable {P : Rules} {Z : Three P} (C : Computad Z)
noncomputable section

open Theta.Strings Theta.Collapse.Wreath

/-- Lemma 3.4. The presentation keeps the original one-skeleton.
The two globes in each composable pair are related to the result by a
triangle of the strict nerve, in the indicated direction. -/
theorem lemma_3_4 :
    FreeExtension faces₁ C.first.inc C.first.generator
      (fun i e => if e then C.graph.dst i else C.graph.src i) ∧
    FreeExtension (L := C.one) faces₂ C.barPlane.second.inc C.barPlane.letter₂
      C.barPlane.box_end ∧
    (∀ p : C.barPlane.Globe₂, encodeBar (decodeBar p) = p) ∧
    (∀ a : C.AntichainCell, decodeBar (encodeBar a) = a) ∧
    (∀ i : P.Box, (decodeBar (C.barPlane.letter₂ (.inr i))).top = Cell3.id (Cell.box P i)) ∧
    (∀ z : Z.shape.Box, (decodeBar (C.barPlane.letter₂ (.inl z))).top =
      Cell3.single (atom Z z)) ∧
    (∀ v : C.graph.Globe₁,
      (decodeBar (C := C) (C.barPlane.second.inc.app (x := disk₂) v)).top =
        Cell3.id (Cell.id v.total.word)) ∧
    (∀ p q : C.barPlane.Globe₂, (decodeBar p).stop = (decodeBar q).start →
      ∃ r : C.barPlane.Globe₂, Triangle (C := theta 3) C.barPlane.two up₁ p q r ∧
        (decodeBar r).top = horizontal.lower (decodeBar p).top (decodeBar q).top) ∧
    (∀ p q : C.barPlane.Globe₂, (decodeBar p).start = (decodeBar q).start →
      vertical.Fits (decodeBar p).top.src (decodeBar q).top.src →
      ∃ r : C.barPlane.Globe₂,
        Triangle (C := theta 2) (homs (C := theta 3) C.barPlane.two) (theta 2).pt p q r ∧
          (decodeBar r).top = vertical.lower (decodeBar p).top (decodeBar q).top) := by
  refine ⟨C.free_first,?_,encode_decode,decode_encode,decode_old C,decode_new C,
    fun v => (C.decode_identity v).2.2,?_,?_⟩
  · have w := C.barPlane.free_second
    rw [show C.barPlane.second.generator = C.barPlane.letter₂ from
      funext C.barPlane.box_generator] at w
    exact w
  · intro p q h
    exact ⟨_,C.barPlane.across_triangle (p := p) (q := q) h,
      (decode_across (p := p) (q := q) h).2.2⟩
  · intro p q h v
    have e := (bar_match p q).mpr v
    exact ⟨_,C.barPlane.along_triangle e h,(decode_along e).2.2⟩

end
end WeakUnits.Rewriting.Computad
