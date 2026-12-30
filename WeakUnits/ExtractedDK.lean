module
public import WeakUnits.EnrichedMapLaws

@[expose] public section

/-! # Dwyer–Kan equivalence is detected and reflected on strict enrichments -/
namespace WeakUnits.Cells.Native.Enrichment.Extraction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open ModelFor.RowProduct (width)
open ModelFor.Horizontal (root)
open ModelFor.Enriched (readHom)
open ModelFor.Endpoints (presentation)
open Shift.Homs (on_pairs H)
variable {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {B : Layer (initial (n+1))} {V : Tower (n+1) B.next n}
    (s : (Tower.step h B V).Recursive)
    {L : Layer (initial (n+1))} {Z : Tower (n+1) L.next n}
    (u : (Tower.step h L Z).Recursive)
    {x y z : A.X PUnit.unit} {l m : B.X PUnit.unit} {t : (theta n).Obj}
open ModelFor.Enriched (lower decoded read_lift outer)
open Tower (Strict)
theorem criterion (p : Arrow (root r) (root s)) :
    p.read.DK ↔ (extract r s p).DK := by
  have m := ModelFor.RowNaturality.marked r s p
  have e := (congrArg Strict.DK (ModelFor.RowNaturality.parts p.read)).symm
  refine (Iff.of_eq e).trans ((Shift.Homs.criterion r (width n) s
    (p := Tower.Coord.head p.read) (q := ModelFor.RowNaturality.tail p.read)).trans ?_)
  constructor
  · rintro ⟨d,u,f⟩
    refine ⟨?_,fun x y => f PUnit.unit x y⟩
    intro y
    obtain ⟨x,w⟩ := d PUnit.unit y
    exact ⟨x,(equivalent s (width n) _ _).mpr w⟩
  rintro ⟨d,f⟩
  refine ⟨?_,Strict.inner m,?_⟩
  · intro a y
    cases a
    obtain ⟨x,w⟩ := d y
    exact ⟨x,(equivalent s (width n) _ _).mp w⟩
  · intro a x y
    cases a
    exact f x y

theorem assembled_dk (F : Functor (category r) (category s)) :
    (assembleMap r s F).read.DK ↔ F.DK := by
  rw [criterion,extract_assemble]

end
end WeakUnits.Cells.Native.Enrichment.Extraction
