module
public import WeakUnits.FourClassifications

@[expose] public section

/-! # The five tests of the diagram span hold for the canonical labels -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}
open Native.String (point)
open Fold (small large)
open AtThree (leg₁ leg₂ leg₃)
open CellLevel
variable {D : Four.{0}} {Z : Pre (siteCat 4)} (k : HomComparison D) (u : Presents (real D) Z)

theorem object_eq (x : D.O) : (lab₀ (canonicalLabel u)).app (x := peak 0) x = objectAt u x := by
  apply congrArg (@(canonicalLabel u).app (small (Disks.pair 4 0)))
  exact Native.String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i)

theorem fixed_pair {n : Nat} {r : Disks.Pair n} {Y : Pre (siteCat n)}
    {x y : (Y.obj (large r)).obj 0} (h : Rel (Fold.projection r Y) x y) :
    Rel (FixedCells.pair r Y) x y := by
  apply Pasting.Arc.send (Pasting.identity _) h
  intro t l
  have e := l.atEnd 0
  exact ⟨(FixedCells.pair r Y).app (Pasting.Arc.atEnd t 0),Prod.ext (Site.Label.at_eq e _ (Fold.side r false))
    (Site.Label.at_eq e _ (Fold.side r true))⟩

open Strings Collapse

theorem lower₁ (Z : Pre (siteCat 4)) :
    FixedCells.pair (Disks.pair 1 0) (Presents.lower₁ Z) =
      FixedCells.pair (Disks.pair 4 0) Z := by
  have a (i : Bool) : (Presents.lower₁ Z).act (Fold.face (Disks.pair 1 0) i) =
      Z.act (Fold.face (Disks.pair 4 0) i) := by
    apply congrArg (@Z.act (small (Disks.pair 4 0)) (large (Disks.pair 4 0)))
    apply Subtype.ext
    cases i <;> exact point_one rfl
  exact congr (congrArg joint (a false)) (a true)

theorem lower₂ (Z : Pre (siteCat 4)) :
    FixedCells.pair (Disks.pair 2 1) (Presents.lower₂ Z) =
      FixedCells.pair (Disks.pair 4 1) Z := by
  have a (i : Bool) : (Presents.lower₂ Z).act (Fold.face (Disks.pair 2 1) i) =
      Z.act (Fold.face (Disks.pair 4 1) i) := by
    apply congrArg (@Z.act (small (Disks.pair 4 1)) (large (Disks.pair 4 1)))
    apply Subtype.ext
    cases i <;> exact Theta.Hom.ext rfl (fun _ _ _ _ => point_one rfl)
  exact congr (congrArg joint (a false)) (a true)

theorem lower₃ (Z : Pre (siteCat 4)) :
    FixedCells.pair (Disks.pair 3 2) (Presents.lower₃ Z) =
      FixedCells.pair (Disks.pair 4 2) Z := by
  have a (i : Bool) : (Presents.lower₃ Z).act (Fold.face (Disks.pair 3 2) i) =
      Z.act (Fold.face (Disks.pair 4 2) i) := by
    apply congrArg (@Z.act (small (Disks.pair 4 2)) (large (Disks.pair 4 2)))
    apply Subtype.ext
    cases i <;> exact Theta.Hom.ext rfl (fun _ _ _ _ => Theta.Hom.ext rfl (fun _ _ _ _ => point_one rfl))
  exact congr (congrArg joint (a false)) (a true)

include k

theorem middle : AtThree.Coverage (canonicalLabel u) where
  planes w := by
    rw [FixedCells.plane,lower₂]
    exact (planes k u w).components
  cubes w := by
    rw [FixedCells.cube,lower₃]
    exact (cubes k u w).components

theorem first_test : at₁.CoversCells (Z := Presents.lower₁ Z) (lab₁ (canonicalLabel u)) := by
  intro w y h
  have c := (arrows k u w).covers
  rw [← lower₁] at c
  obtain ⟨x,l⟩ := c.onto y (Prod.ext
    ((h false).trans (object_eq u w.src)) ((h true).trans (object_eq u w.tgt)))
  refine ⟨x,?_⟩
  change Rel (boundaryMap _) y ((lab₁ (canonicalLabel u)).app (cell₁ D ⟨w,x⟩))
  erw [label₁ (v := canonicalLabel u) x,AtThree.read_edge]
  unfold boundaryMap
  rw [top_boundary]
  exact FixedCells.fixed (r := Disks.pair 1 0) (Y := Presents.lower₁ Z) l

theorem fourth_test : at₄.CoversCells (Z := Z) (canonicalLabel u) := by
  intro w y h
  obtain ⟨x,l⟩ := (top k u w).covers.onto y (Prod.ext
    ((h false).trans (AtThree.read_cube (canonicalLabel u) w.src))
    ((h true).trans (AtThree.read_cube (canonicalLabel u) w.tgt)))
  refine ⟨x,?_⟩
  unfold boundaryMap
  rw [top_boundary]
  exact FixedCells.fixed l

theorem uniqueness : at₄.Distinguishes (Z := Z) (canonicalLabel u) := by
  intro w x y e
  unfold boundaryMap at e
  rw [top_boundary] at e
  exact (top k u w).separates trivial x y (fixed_pair e)

theorem tests : Tests (canonicalLabel u) :=
  ⟨fun y => by
    obtain ⟨x,j⟩ := (objects_realized u).onto y
    exact ⟨x,(congrArg ((low₀ Z).obj (peak 0)).cls (object_eq u x)).trans j⟩,
    first_test k u,middle k u,fourth_test k u,uniqueness k u⟩

end Classified

theorem classifies : Classifies :=
  fun r u => Classified.tests r.comparisons u

/-- A natural span of strict maps whose legs are pointwise weak
    equivalences, with no extra comparison or coverage data supplied by
    the input diagram. -/
theorem ModelDiagram.realized_span {J : Category.{0,0}} (A : ModelDiagram J) :
    ∃ M : ModelDiagram J, Nonempty (WeakChange (C := withHoms) M A) ∧
      Nonempty (WeakChange (C := withHoms) M A.sectionOf) :=
  A.via_section classifies

end
end WeakUnits.Theta.Indexed
