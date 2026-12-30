module
public import Geometry.RecursiveProductPreservation

@[expose] public section

/-! # Small disjoint unions in the recursive categories -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace OrdinaryShadow
open Spine Ends
variable {I : Type}

variable (X : I → Models n)

def disjoint : Models n :=
  ⟨atZero (Recursive.sum (fun i => expand (X i).obj)),admissible_zero
    ((tuples_iff _).mpr ((split_iff (sumSplit _)).mp
      (fun i => (tuples_iff _).mp (X i).property)))⟩

def inject (i : I) : X i ⟶ disjoint X :=
  homMk { app _ := ↾fun z => ⟨i,z⟩, naturality _ _ _ := rfl }

def desc {Y : Models n} (u : ∀ i, X i ⟶ Y) : disjoint X ⟶ Y :=
  homMk {
    app p := ↾fun z => (u z.1).hom.app p z.2
    naturality := by
      intro p q f
      apply ConcreteCategory.hom_ext
      intro z
      exact ConcreteCategory.congr_hom ((u z.1).hom.naturality f) z.2 }

theorem joint {Y : Models n} (a b : disjoint X ⟶ Y)
    (h : ∀ i, inject X i ≫ a = inject X i ≫ b) : a = b := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro z
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f => f.hom) (h z.1)) p) z.2

def cofanColimit : IsColimit (Cofan.mk (disjoint X) (inject X)) :=
  Cofan.IsColimit.mk _ (fun s => desc X s.inj) (fun _ _ => rfl)
    (fun _ _ a => joint X _ _ a)

end OrdinaryShadow
end
end WeakUnits.Geometry.Multi.Iteration
