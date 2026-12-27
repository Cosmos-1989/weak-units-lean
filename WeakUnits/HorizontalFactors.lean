module
public import WeakUnits.VerticalFactors

@[expose] public section

/-! # Both inputs to a horizontal product are proper globe factors -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Native.String Family.Mark
namespace Footprint
variable {G : U.Ends → Type} {x y z : Tile G} {p q : Alphabet.Word (two G)}

theorem horizontal (p : H x y z) : Children x y z := by
  obtain ⟨l,r⟩ := less p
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
        constructor
        · exact direct (Profile.disk 1).two t _ (positive_leg (site 1) _ .fst)
            (Native.String.fst (N := Band.vertical G) (x := (topGlobe 1).obj)
              (u := u) (v := v) (w := w) X Y (by decide)) t₀ l
        exact direct (Profile.disk 1).two t _ (positive_leg (site 1) _ .snd)
          (Native.String.snd (N := Band.vertical G) (x := (topGlobe 1).obj)
            (u := u) (v := v) (w := w) X Y (by decide)) t₀ r

end Footprint

end
end WeakUnits.Cells.Plane
