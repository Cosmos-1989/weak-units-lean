module
public import WeakUnits.GlobeFactors

@[expose] public section

/-! # Both inputs to a vertical product are proper globe factors -/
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

theorem vertical (p : Vt x y z) : Children x y z := by
  obtain ⟨l,r⟩ := less p
  cases p with
  | join h x y =>
    cases h with
    | low q => exact (Nat.lt_irrefl 1 ((objects O).next.below q)).elim
    | top h a b c =>
      let B := bin (N := Band.last G) (x := (topGlobe 0).obj) (u := a) (v := b) (w := c) x y
      let t := bead (N := Band.vertical G) (x := (Profile.disk 0).two.shape) B
      have t₀ := (total_bead (N := Band.vertical G) (by decide) (Profile.disk 0).two B).trans
        (congrArg (bead (N := Band.vertical G) (x := (topGlobe 1).obj))
          (total_bin (N := Band.last G) (u := a) (v := b) (w := c) (by decide) x y))
      have f (j : Side) := Native.String.up (N := Band.vertical G) (by decide)
        (x := (Profile.disk 0).two.shape) B _ (positive_leg (site 0) (topGlobe 0).obj j)
      let g := bead (N := Band.vertical G) (x := (topGlobe 1).obj) (b := (bd a b).wall)
      constructor
      · exact direct (Profile.disk 0).two.one t _ (up_mem (positive_leg (site 0) _ .fst))
          ((f .fst).trans (congrArg g (Native.String.fst (N := Band.last G)
            (x := (topGlobe 0).obj) (u := a) (v := b) (w := c) x y (by decide)))) t₀ l
      exact direct (Profile.disk 0).two.one t _ (up_mem (positive_leg (site 0) _ .snd))
        ((f .snd).trans (congrArg g (Native.String.snd (N := Band.last G)
          (x := (topGlobe 0).obj) (u := a) (v := b) (w := c) x y (by decide)))) t₀ r

end Footprint

end
end WeakUnits.Cells.Plane
