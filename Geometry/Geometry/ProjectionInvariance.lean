module
public import Geometry.VerticalIsomorphisms
public import Geometry.OrdinaryCategories

@[expose] public section

/-! # Any functor inverting vertical equivalences identifies entire homotopies -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

open SSet
variable {A B C D : Diagram.{u}}

open Rezk.Kan (Invertible Homotopic atEnd evaluate)
open Tamsamani.Transfer (cylinder)
universe w z

def verticalEquivalences : MorphismProperty Diagram.{u} :=
  fun _ _ f => Invertible (readMap f)

theorem projects : verticalEquivalences.{u}.IsInvertedBy project :=
  fun _ _ f e => (isIso_iff f).mpr e

def lower {n : ℕ} (t s : Delta n 1) : Delta n 1 :=
  ⟨fun i => min (t.app i) (s.app i),fun a b h => min_le_min (t.mono a b h) (s.mono a b h)⟩

def contract (X : Space.{u} 1) : Tamsamani.Hom (cylinder (cylinder X)) (cylinder X) :=
  ⟨fun z => (lower z.1 z.2.1,z.2.2),fun _ _ _ => rfl⟩

theorem contracts (X : Space.{u} 1) : Invertible (Rezk.Kan.forget X) := by
  refine ⟨atEnd 0 X,Homotopic.symm (.of_edge (contract X) ?_ ?_),.refl _⟩
  · apply Tamsamani.Hom.ext
    intro p k x
    refine Prod.ext ?_ rfl
    exact Delta.ext fun j => min_eq_left (Fin.zero_le _)
  apply Tamsamani.Hom.ext
  intro p k x
  refine Prod.ext ?_ rfl
  exact Delta.ext fun j => min_eq_right (show x.1.app j ≤ (1 : Fin 2) by change (x.1.app j).val ≤ 1; omega)

variable {T : Type w} [Category.{z} T] (F : Diagram.{u} ⥤ T)
    (h : verticalEquivalences.IsInvertedBy F)

include h in
theorem ends (X : Space.{u} 1) : F.map (induced (atEnd 0 X)) = F.map (induced (atEnd 1 X)) := by
  let p := induced (Rezk.Kan.forget X)
  have : IsIso (F.map p) := h p ((isIso_iff p).mp ((isIso_write _).mpr (contracts X)))
  apply (cancel_mono (F.map p)).mp
  rw [← F.map_comp,← F.map_comp]
  rfl

include h in
theorem same_maps {f g : Tamsamani.Hom X Y} (e : Homotopic f g) :
    F.map (induced f) = F.map (induced g) := by
  induction e with
  | edge m =>
    change F.map (induced (atEnd 0 X) ≫ induced m) = F.map (induced (atEnd 1 X) ≫ induced m)
    rw [F.map_comp,F.map_comp,ends F h]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r

include h in
theorem descends {f g : A ⟶ B} (e : project.map f = project.map g) : F.map f = F.map g := by
  have d := same_maps F h ((identified f g).mp e)
  have w (u : A ⟶ B) : F.map u =
      F.map (counit A).inv ≫ F.map (induced (readMap u)) ≫ F.map (counit B).hom := by
    rw [← F.map_comp,← F.map_comp]
    rfl
  exact (w f).trans ((congrArg (fun t =>
    F.map (counit A).inv ≫ t ≫ F.map (counit B).hom) d).trans (w g).symm)

end
end WeakUnits.Geometry.Bisimplicial
