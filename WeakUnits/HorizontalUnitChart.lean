module
public import WeakUnits.VerticalChart

@[expose] public section

/-! # Two adjacent loops and their common lower composite -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Native.String Family.Mark
open PureSite.Binary
namespace Chart
variable {G : U.Ends → Type} {x y z : Tile G}

theorem horizontal_picture (p : H x y z) :
    ∃ f : Picture 0 x y z, x.src = x.tgt → y.src = y.tgt →
      ∃ t : Labels G (place wires), Covers flatten f.chart t := by
  cases p with
  | join h x y =>
    cases h with
    | top h => contradiction
    | low q a b c d =>
      cases q with
      | low t => exact (Nat.not_lt_zero _ (initial.below t)).elim
      | top h u v w =>
        let X := bead (N := Band.last G) (x := (topGlobe 0).obj) (b := bd a b) x
        let Y := bead (N := Band.last G) (x := (topGlobe 0).obj) (b := bd c d) y
        let t := bin (N := Band.vertical G) (x := (topGlobe 1).obj)
          (u := u) (v := v) (w := w) X Y
        have t₀ := (total_bin (N := Band.vertical G) (u := u) (v := v) (w := w) (by decide) X Y).trans
          (congrArg (bead (N := Band.vertical G) (x := (topGlobe 1).obj))
            (bead_mul (N := Band.last G) (x := (topGlobe 0).obj)
              (high (by decide) u v w) (r := a) (s := b) (t := c) (u := d) x y))
        refine ⟨⟨t,?_,?_,t₀⟩,?_⟩
        · exact Native.String.fst (N := Band.vertical G) (x := (topGlobe 1).obj)
            (u := u) (v := v) (w := w) X Y (by decide)
        · exact Native.String.snd (N := Band.vertical G) (x := (topGlobe 1).obj)
            (u := u) (v := v) (w := w) X Y (by decide)
        intro l r
        obtain rfl : a = b := eq_of_heq (Piece.mk.inj l).2
        obtain rfl : c = d := eq_of_heq (Piece.mk.inj r).2
        let row := bin (N := Band.vertical G) (x := (theta 1).pt) (u := u) (v := v) (w := w)
          (Native.String.point (Band.last G) a) (Native.String.point (Band.last G) c)
        refine ⟨row,?_⟩
        rintro (_|T) f q
        · cases f
        refine low_equal (Z := fun _ : Fin 2 => (topGlobe 1).obj) (R := fun _ => (theta 1).pt)
          t row flatten.arrow (d := rfl) ⟨fun _ _ => rfl,?_⟩
          f.val ((skeleton f (real _)).mp q) f.property (flatten.res f q).property
        intro j k e
        change k ≤ 1 at e
        rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 from by intro j; omega) j with rfl|rfl <;>
          rcases (show k = 0 ∨ k = 1 from by omega) with rfl|rfl <;> rfl

theorem horizontal_chart (p : H x y z) (l : x.src = x.tgt) (r : y.src = y.tgt) :
    ∃ (f : Picture 0 x y z) (t : Labels G (place wires)), Covers flatten f.chart t := by
  obtain ⟨f,h⟩ := horizontal_picture p
  exact ⟨f,h l r⟩

end Chart

end
end WeakUnits.Cells.Plane
