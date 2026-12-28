module
public import Geometry.DiagramSourceIso

@[expose] public section

/-! # Transporting a strict span and detecting every transition in the indexing category -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Labelled Sides)
open Cells Cells.Native

open Cells.Algebraic (source recDiagram)
open Categories (Base)

variable {Y : J ⥤ Pure}

open Ordinary (Relative RelFun)
open Rewriting.Construction.Tower.Replacement (withHoms)

open Categories (weak includeWords)
variable {C : Relative.{1,0}} {A B : J ⥤ Base C}

def WeakLeg (A B : J ⥤ Base C) : Prop :=
  ∃ t : A ⟶ B, ∀ x, weak C (t.app x)

theorem WeakLeg.inverted {D : Type*} [Category* D] (w : WeakLeg A B)
    {F : Base C ⥤ D} (e : (weak C).IsInvertedBy F) : Nonempty (A ⋙ F ≅ B ⋙ F) := by
  obtain ⟨t,h⟩ := w
  have a (x : J) : IsIso ((Functor.whiskerRight t F).app x) := e _ (h x)
  let _ : IsIso (Functor.whiskerRight t F) := NatIso.isIso_of_isIso_app _
  exact ⟨asIso (Functor.whiskerRight t F)⟩

theorem WeakSpan.inverted {D : Type*} [Category* D] {A : Fin 2 → J ⥤ Base C} (w : WeakSpan A)
    {F : Base C ⥤ D} (e : (weak C).IsInvertedBy F) : Nonempty (A 0 ⋙ F ≅ A 1 ⋙ F) := by
  obtain ⟨M,h⟩ := w
  have k (j) := WeakLeg.inverted (A := M) (B := A j) (h j) e
  exact ⟨(k 0).some.symm.trans (k 1).some⟩

theorem same_isos {D : Type*} [Category* D] {P Q : J ⥤ D} (e : P ≅ Q)
    {x y : J} (f : x ⟶ y) : IsIso (P.map f) ↔ IsIso (Q.map f) := by
  have k {U V : J ⥤ D} (a : U ≅ V) [IsIso (U.map f)] : IsIso (V.map f) := by
    have v : V.map f = a.inv.app x ≫ U.map f ≫ a.hom.app y := by
      rw [a.hom.naturality,← Category.assoc,a.inv_hom_id_app,Category.id_comp]
    rw [v]
    infer_instance
  exact ⟨fun _ => k e, fun _ => k e.symm⟩

theorem WeakLeg.detects [(weak C).IsMultiplicative] (w : WeakLeg A B)
    (d : WeakUnits.Geometry.Localization.ExactMarks C) {x y : J} (f : x ⟶ y) :
    weak C (A.map f) ↔ weak C (B.map f) := by
  have i : (weak C).IsInvertedBy (includeWords C) := fun {_ _} g h => (d.words g).mp h
  exact (d.words _).trans ((same_isos (w.inverted i).some f).trans (d.words _).symm)

end
end WeakUnits.Geometry.Sites.Diagrams
