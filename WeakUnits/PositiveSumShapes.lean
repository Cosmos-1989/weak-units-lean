module
public import WeakUnits.DisjointDiagramFibres

@[expose] public section

/-! # Unique decomposition of positive diagrams in a strict disjoint union -/
namespace WeakUnits.Cells.Native.Union
open Tower (Strict)
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable {s : Separated f}
variable {U : ∀ i, Tower w (S i) n} {V : Tower w T n} {j : ∀ i, Strict (f i) (U i) V}
open Tower.Coord (head)

theorem Forms.distinct (c : Forms s U V j) (t : (theta n).Obj) {i l : I}
    {a : C i} {b : C l} (x : ((U i).system.atShape t).X a) (y : ((U l).system.atShape t).X b)
    (e : (⟨(f i).map a,((j i).onNerve.atShape t).val a x⟩ : Σ r, (V.system.atShape t).X r) =
      ⟨(f l).map b,((j l).onNerve.atShape t).val b y⟩) : i = l := by
  cases c with
  | @last d C B S T f s A =>
    exact congrArg (fun u => (unpack (A := A) (f := f) u).1) e
  | @step d n C B S T f s A U V j h p =>
    exact congrArg (fun u : Σ b, String V.system b t =>
      (tag (f := f) (A := A) (u.2.node 0 (Nat.zero_le _))).1) e

namespace Raw
variable (X : I → Globular n) (t : (theta n).Obj)

abbrev Shapes (U : Globular n) := (U.system.atShape t).X PUnit.unit

def combine (y : Σ i, Shapes t (X i)) : Shapes t (sum X) :=
  ((ι X y.1).onNerve.atShape t).val PUnit.unit y.2

theorem onto : Function.Surjective (combine X t) := by
  intro x
  obtain ⟨i,a,y,_,e⟩ := (diagram X).forms.total t PUnit.unit x
  exact ⟨⟨i,y⟩,eq_of_heq e⟩

theorem inj : Function.Injective (combine X t) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  have d : i = j := (diagram X).forms.distinct t (i := i) (l := j)
    (a := PUnit.unit) (b := PUnit.unit) x y
    (congrArg (fun z => (⟨PUnit.unit,z⟩ : Σ r, ((sum X).system.atShape t).X r)) e)
  subst j
  exact congrArg (Sigma.mk i) ((diagram X).forms.injective t i PUnit.unit e)

end Raw

end
end WeakUnits.Cells.Native.Union
