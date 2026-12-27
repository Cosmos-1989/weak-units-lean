module
public import WeakUnits.JointComparison

@[expose] public section

/-! # Labelling the pure nerve by a simultaneous comparison -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section
variable {J : Category.{0,0}} {a b c : J.Obj}
open Cells.Native Cells.Native.Levels
variable {D : Four.{0}} {Z : Pre (siteCat 4)}

def canonicalLabel (u : Presents (real D) Z) : AtThree.FullLabels D Z where
  app := by
    rintro (_|x) s
    · cases s
    exact (u.compare.val (some x)).app (((Realization.insert (marks D)).val x.val).app (m := 0) s)
  natural := by
    rintro (_|x) (_|y) f t
    · cases t
    · cases f
    · cases t
    exact (congrArg ((u.compare.val (some x)).app (m := 0))
      ((Realization.insert (marks D)).natural f.val f.property t)).trans
        (u.compare.natural f _)


open CellLevel
structure Tests (v : AtThree.FullLabels D Z) : Prop where
  objects : ∀ y : ((low₀ Z).obj (peak 0)).obj 0, ∃ x : D.O,
    ((low₀ Z).obj (peak 0)).cls ((lab₀ v).app (x := peak 0) x) = ((low₀ Z).obj (peak 0)).cls y
  arrows : at₁.CoversCells (Z := Presents.lower₁ Z) (lab₁ v)
  middle : AtThree.Coverage v
  top : at₄.CoversCells (Z := Z) v
  separates : at₄.Distinguishes (Z := Z) v

def Classifies : Prop := ∀ {D : Four.{0}} {Z : Pre (siteCat 4)}, Recursive D →
  ∀ u : Presents (real D) Z, Tests (canonicalLabel u)

namespace ModelDiagram
variable (A : ModelDiagram J) {R : Target (opposite J) (siteCat 4)} {H : Common R}

abbrev realized : CompleteDiagram J := applyFunctor A realizationFunctor
abbrev sectionOf : ModelDiagram J := applyFunctor A.realized sectionFunctor

def labelled (s : CompleteDiagram.Comparison A.realized H) : Labelled A.strict R where
  label := {
    val := fun a => canonicalLabel (s.present a)
    natural := by
      rintro a b (_|x) f t
      · cases t
      have k := Recursive.natural (A.map f).property
      have e := congrArg (fun r => (Mor.val r x.val).app (m := 0) t) k
      exact (congrArg ((s.arrow.val a).val (some x)).app e.symm).trans (s.arrow.natural f _) }


theorem span_of_comparisons (c : Classifies) (A : Fin 2 → ModelDiagram J)
    (s : ∀ j, CompleteDiagram.Comparison (A j).realized H) :
    ∃ M : ModelDiagram J, ∀ j, Nonempty (WeakChange (C := withHoms) M (A j)) := by
  have t (j) (a) := c (recursive_source ((A j).obj a)) ((s j).present a)
  exact span A (fun j => (A j).labelled (s j)) H
    ⟨⟨fun a j => (t j a).objects,fun j a => (t j a).arrows,fun j a => (t j a).middle⟩,
      fun j a => (t j a).top,fun j a => (t j a).separates⟩

theorem via_section (c : Classifies) :
    ∃ M : ModelDiagram J, Nonempty (WeakChange (C := withHoms) M A) ∧
      Nonempty (WeakChange (C := withHoms) M A.sectionOf) := by
  let P : Fin 2 → ModelDiagram J := Fin.cases A (Fin.cases A.sectionOf (fun i => Fin.elim0 i))
  have s : ∀ j, CompleteDiagram.Comparison (P j).realized A.realized.common :=
    Fin.cases A.realized.standard (Fin.cases A.realized.sections (fun i => Fin.elim0 i))
  obtain ⟨M,m⟩ := span_of_comparisons c P s
  exact ⟨M,m 0,m 1⟩

end ModelDiagram

end
end WeakUnits.Theta.Indexed
