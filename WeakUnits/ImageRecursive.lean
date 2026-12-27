module
public import WeakUnits.ImageInner

@[expose] public section

/-! # Recursive weak units are invariant under cellular covers -/

namespace WeakUnits.Theta.Indexed
open Cells Cells.Native Cells.Native.FourNerve
noncomputable section
variable {U V : Four.{0}} {f : StrictMap U V}
namespace CoversAll
variable (c : CoversAll f)
open Labels Labels.Arrays
open ChangeRows (equiv admits_image)

variable (r : Recursive U)
include c r

theorem image_rel₃ : Related (n := 0) (N := last V) (h := by decide) (D₃ V) = V.rel3 :=
  adjacent_last (L := V.four) (h := by decide) (D₃ V) (c.image_layer₃ r).correct

theorem image_mark₂ : UnitMarking (n := 1) (N := third V) (h := by decide) (D₂ V) :=
  point_marks (n := 0) (L := V.three) (K := last V) (j' := by decide) (h := by decide)
    (F := D₂ V) (c.image_rel₃ r) (marks₂ V)

theorem image_layer₂ : LayerTest (n := 1) (N := third V) (h := by decide)
    (D₂ V) (c.image_layer₃ r).products :=
  (c.image_row₂ r).layer (c.image_layer₃ r).products (c.image_mark₂ r)

theorem image_equiv₂ : EquivAll (keeps₂ c.unital) :=
  equiv (n := 1) (h := by decide) (m := onThird f) (U := D₂ U) (U' := D₂ V)
    (keeps₂ c.unital) c.two r.comparisons.hom₃ (c.image_layer₂ r).correct (c.image_equiv₃ r)

theorem image_rel₂ : Related (n := 1) (N := third V) (h := by decide) (D₂ V) = V.rel2 :=
  (adjacent_next (n := 0) (L := V.three) (K := last V) (j' := by decide) (h := by decide)
    (D₂ V) (c.image_layer₂ r).correct).trans (congrArg (Adjacent V.three 2 rfl) (c.image_rel₃ r))

theorem image_mark₁ : UnitMarking (n := 2) (N := second V) (h := by decide) (D₁ V) :=
  point_marks (n := 1) (L := V.two) (K := third V) (j' := by decide) (h := by decide)
    (F := D₁ V) (c.image_rel₂ r) (marks₁ V)

theorem image_pairs₂ : ProductMarks (D₂ V) :=
  up_products (c.image_mark₂ r) (c.image_pairs₃ r) ((point_pairs (n := 0) (L := V.three)
    (K := last V) (j' := by decide) (h := by decide) (F := D₂ V) (c.image_rel₃ r)).mpr
    (c.image_three r))

theorem image_row₁ : Admits (n := 2) (N := second V) (h := by decide) (D₁ V) :=
  admits_image (n := 2) (h := by decide) (m := onSecond f) (U := D₁ U) (U' := D₁ V)
    (keeps₂ c.unital) (c.image_equiv₂ r)
    (high_marks (c.image_pairs₂ r)) c.wall₁ c.one r.row₁

theorem image_layer₁ : LayerTest (n := 2) (N := second V) (h := by decide)
    (D₁ V) (c.image_layer₂ r).products :=
  (c.image_row₁ r).layer (c.image_layer₂ r).products (c.image_mark₁ r)

theorem image_equiv₁ : EquivAll (keeps₁ c.unital) :=
  equiv (n := 2) (h := by decide) (m := onSecond f) (U := D₁ U) (U' := D₁ V)
    (keeps₁ c.unital) c.one r.comparisons.hom₂ (c.image_layer₁ r).correct (c.image_equiv₂ r)

theorem image_pairs₁ : ProductMarks (D₁ V) :=
  up_products (c.image_mark₁ r) (c.image_pairs₂ r) ((point_pairs (n := 1) (L := V.two)
    (K := third V) (j' := by decide) (h := by decide) (F := D₁ V) (c.image_rel₂ r)).mpr
    (c.image_two r))

theorem image_row₀ : Admits (n := 3) (N := first V) (h := by decide) (D₀ V) :=
  admits_image (n := 3) (h := by decide) (m := onFirst f) (U := D₀ U) (U' := D₀ V)
    (keeps₁ c.unital) (c.image_equiv₁ r)
    (high_marks (c.image_pairs₁ r)) (fun w => ⟨w,rfl⟩) (fun _ => c.obj) r.row₀

/-- Descent of recursive units needs only a cover, with no section and
no chosen family of units compatible with the map. -/
theorem recursive_image : Recursive V :=
  ⟨c.image_row₃ r,c.image_row₂ r,c.image_row₁ r,c.image_row₀ r⟩

omit r in
theorem recursive_iff : Recursive U ↔ Recursive V :=
  ⟨c.recursive_image,c.recursive⟩

end CoversAll
end
end WeakUnits.Theta.Indexed
