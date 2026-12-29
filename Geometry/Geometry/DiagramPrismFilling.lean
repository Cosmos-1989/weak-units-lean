module
public import Geometry.DiagramPrismIso
public import Geometry.SmallLifting

@[expose] public section

/-! # Every family of diagram homotopies extends across any simplicial monomorphism -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
namespace Families
open Theta.Indexed.Parameters
variable {W : Wide I} {M N : Source (Index J) (Augmented.cat W)}
    {T U : J ⥤ PositiveDiagram W} {K L : SSet.{0}}
open SSet MonoidalCategory Joyal.Prism
variable {X Y : Pasting.Simp} {n : ℕ}

def Fills (K : SSet.{0}) : Prop :=
  ∀ {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (f : A ⟶ K), ∃ g : B ⟶ K, i ≫ g = f

theorem fills_of_iso (X : Pasting.Simp) (v : diagram X ≅ K)
    (h : Pasting.Fillers.Acyclic X) : Fills K := by
  intro A B i m f
  let q := arrow (Pasting.Fillers.terminate X)
  have k : Small.Trivial q := (Small.trivial_iff q).mpr h.trivial
  have : HasLiftingProperty i q := k i m
  let t : B ⟶ diagram (Pasting.discrete Unit) :=
    SSet.const (Y := diagram (Pasting.discrete Unit)) ()
  have s : CommSq (f ≫ v.inv) i q t := by
    constructor
    apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  exact ⟨s.lift ≫ v.hom,by rw [← Category.assoc,s.fac_left,Category.assoc,v.inv_hom_id,Category.comp_id]⟩

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
