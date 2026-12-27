module
public import WeakUnits.BinaryChart

@[expose] public section

/-! # Vertical composite with either boundary level repeated -/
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

theorem vertical_chart (p : Vt x y z) :
    ∃ r : Picture 1 x y z,
      (x.src = x.tgt → Covers (merge 0) r.chart (disk y)) ∧
      (y.src = y.tgt → Covers (merge 1) r.chart (disk x)) := by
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
      have arms (j) : (port (1 : Fin 2) j).val =
          (⟨Strings.up (input 1 0 j),up_mem (inert_mem 1 _ (input_inert 1 0 j))⟩ :
            (siteCat 2).hom (peak 2) (pos 1)) := Subtype.ext (port_up j)
      refine ⟨⟨t,?_,?_,t₀⟩,?_,?_⟩
      · rw [arms]
        exact (f .fst).trans (congrArg g (Native.String.fst (N := Band.last G)
          (x := (topGlobe 0).obj) (u := a) (v := b) (w := c) x y (by decide)))
      · rw [arms]
        exact (f .snd).trans (congrArg g (Native.String.snd (N := Band.last G)
          (x := (topGlobe 0).obj) (u := a) (v := b) (w := c) x y (by decide)))

      · intro e
        obtain rfl : a = b := eq_of_heq (Piece.mk.inj e).2
        rintro (_|T) u p
        · cases u
        refine low_equal (Z := fun _ : Fin 1 => shape 1 0) (R := fun _ => (topGlobe 1).obj)
          t (g (bead (N := Band.last G) (b := bd a c) y)) (merge 0).arrow
          (d := rfl) ⟨fun j _ => by cases j <;> rfl,?_⟩ u.val ((skeleton u (real _)).mp p)
          u.property ((merge 0).res u p).property
        intro j k l
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        change k ≤ 2 at l
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 from by omega) with rfl|rfl|rfl <;> rfl

      intro e
      obtain rfl : b = c := eq_of_heq (Piece.mk.inj e).2
      rintro (_|T) u p
      · cases u
      refine low_equal (Z := fun _ : Fin 1 => shape 1 0) (R := fun _ => (topGlobe 1).obj)
        t (g (bead (N := Band.last G) (b := bd a b) x)) (merge 1).arrow
        (d := rfl) ⟨fun j _ => by cases j <;> rfl,?_⟩ u.val ((skeleton u (real _)).mp p)
        u.property ((merge 1).res u p).property
      intro j k l
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      change k ≤ 2 at l
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 from by omega) with rfl|rfl|rfl <;> rfl

end Chart

end
end WeakUnits.Cells.Plane
