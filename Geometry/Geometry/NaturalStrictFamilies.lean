module
public import Geometry.DiagramProjectionNerve
public import WeakUnits.PreservesStrictGenerators

@[expose] public section

/-! # A natural path with the given strict projections and a generator test on individual cells -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source StrictAction Projection Sides View Preserves₁ Preserves₂ Preserves₃)
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Categories (Base)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {D E : J → Four.{0}}
open Theta.Indexed.Generation
open Theta.Positive.PureSite.Extension
variable (A : Fin 2 → J ⥤ Base Algebraic.source) (p : ∀ j, Diagrams.pureNerve (A j) ⟶ T)
def All : Prop :=
    (∀ {O : J → Type} {F : ∀ a, (objects (O a)).Ends → Type}
      {M : StrictAction (J := Index J) (fun a => free₁ (F a))}
      (q : ∀ j, diagram (J := J) M ⟶ (A j ⋙ forget)) (t : Sends₁ M),
      Families.Stable (J := J) (fun a => letters₁ (F a))
        (Preserves₁.action ((preserves₁ M).mpr t)) (raise₁ (extend T) M) (ends A p M q)) ∧
    (∀ {O : J → Type} {F : ∀ a, (objects (O a)).Ends → Type}
      {G : ∀ a, (PathCode.paths (F a)).Ends → Type}
      {M : StrictAction (J := Index J) (fun a => free₂ (G a))}
      (q : ∀ j, diagram (J := J) M ⟶ (A j ⋙ forget)) (t : Sends₂ M),
      Families.Stable (J := J) (fun a => letters₂ (G a))
        (Preserves₂.action ((preserves₂ M).mpr t)) (raise₂ (extend T) M) (ends A p M q)) ∧
    (∀ {O : J → Type} {F : ∀ a, (objects (O a)).Ends → Type}
      {G : ∀ a, (PathCode.paths (F a)).Ends → Type}
      {K : ∀ a, (Cells.free (PathCode.paths (F a)).next (G a)).Ends → Type}
      {M : StrictAction (J := Index J) (fun a => free₃ (K a))}
      (q : ∀ j, diagram (J := J) M ⟶ (A j ⋙ forget)) (t : Sends₃ M),
      Families.Stable (J := J) (fun a => letters₃ (K a))
        (Preserves₃.action ((preserves₃ M).mpr t)) (raise₃ (extend T) M) (ends A p M q))

theorem from_families (h : Families.AllFamilies (paired A p)) : All A p := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro O F M q t
    rw [← funext (on_ends A p M q)]
    exact a (as_span A p M q) ((preserves₁ M).mpr t)
  · intro O F G M q t
    rw [← funext (on_ends A p M q)]
    exact b (as_span A p M q) ((preserves₂ M).mpr t)
  · intro O F G K M q t
    rw [← funext (on_ends A p M q)]
    exact c (as_span A p M q) ((preserves₃ M).mpr t)

theorem lemma_12_1 (h : PositiveFibrant T) (u : ∀ x, ObjectPresentation (T.obj x))
    (c : ∀ j, Compares h (p j) u) : All A p :=
  from_families A p (Families.lemma_12_1 A p h u c)

end
end WeakUnits.Geometry.Sites.Diagrams.Free
