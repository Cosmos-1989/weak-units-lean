module
public import Geometry.SegalFibrePullback
public import WeakUnits.VertexFibration

@[expose] public section

/-! # Kan fibrations of the joint vertex maps in complete Segal spaces -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan (Fibrant Invertible)
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace SegalFibre
variable {m n k : ℕ} {X Y Z : Space.{1} 1} {K : SSet.{1}}

open Limits
open Rezk.Kan.MG.VertexEvaluation (tuples coordinate evaluation)
open HomotopicalAlgebra SSet.modelCategoryQuillen

def project (X : Space.{1} 1) (i : Fin (m+1)) : Large.nerve (tuples X m) ⟶ row X 0 :=
  Large.induced (coordinate X i)

def distribute (X : Space.{1} 1) (m : ℕ) : Large.nerve (tuples X m) ⟶ vertices X m :=
  Pi.lift (fun i => project X i)

def collect (X : Space.{1} 1) (m : ℕ) : vertices X m ⟶ Large.nerve (tuples X m) where
  app j := ↾fun x i => (Pi.π (fun _ : Fin (m+1) => row X 0) i).app j x
  naturality j l d := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom ((Pi.π (fun _ : Fin (m+1) => row X 0) i).naturality d) x

theorem distribute_at (X : Space.{1} 1) (i : Fin (m+1)) :
    distribute X m ≫ Pi.π _ i = project X i := by simp [distribute]

instance (X : Space.{1} 1) (m : ℕ) : IsIso (distribute X m) := by
  refine ⟨collect X m,?_,?_⟩
  · apply SSet.hom_ext
    intro j
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (distribute_at X i) j) x
    exact e
  apply Pi.hom_ext
  intro i
  rw [Category.assoc,distribute_at,Category.id_comp]
  rfl

theorem eval_coordinate (X : Space.{1} 1) (m : ℕ) :
    Large.induced (evaluation X m) ≫ distribute X m = eval X m := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc,distribute_at]
  exact (show eval X m ≫ Pi.π _ i = atIndex X i by simp [eval]).symm

theorem eval_fibration (h : Rezk.Kan.Fibrant X) (m : ℕ) : Fibration (eval X m) := by
  rw [← eval_coordinate]
  change Fibration (Large.induced (evaluation X m) ≫ distribute X m)
  have u : Fibration (Large.induced (evaluation X m)) :=
    Large.fibre_iff.mp (MG.VertexEvaluation.fibration h m)
  rw [SSet.modelCategoryQuillen.fibration_iff] at u ⊢
  exact MorphismProperty.RespectsIso.postcomp _ (distribute X m) _ u

theorem homotopy_fibre (h : CSS.Complete X) (a : Tuple X m) :
    Fibration (eval X m) ∧
    IsPullback (fixed X a).ι (Limits.terminal.from (strings X a)) (eval X m) (tuple a) ∧
    SSet.KanComplex (strings X a) :=
  ⟨eval_fibration h.fibrant _,isPullback a,kan h.fibrant a⟩

end SegalFibre
end
end WeakUnits.Geometry.Bisimplicial
