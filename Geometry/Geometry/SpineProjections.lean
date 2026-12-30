module
public import Geometry.SimplicialSpineLimit

@[expose] public section

/-! # The existing sum of products has the projections of an iterated pullback -/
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

namespace Spine
abbrev Z (A : Rows (n+1)) := (series A).obj (op ⦋0⦌)

def vertex (j : Fin (m+1)) : stringRow A m ⟶
    (Functor.const (Axis n)ᵒᵖ).obj (vertices (Z A)) where
  app _ := ↾fun x => x.1 j
  naturality _ _ _ := rfl

def project (A : Rows (n+1)) (j : Fin (m+1)) : stringRow A m ⟶ Z A :=
  vertex j ≫ collapse (Z A)

def extract (A : Rows (n+1)) (j : Fin m) :
    stringRow A m ⟶ (series A).obj (op ⦋1⦌) where
  app _ := ↾fun x => (x.2 j).val
  naturality _ _ _ := rfl

theorem commutes (A : Rows (n+1)) (j : Fin m) (b : Fin 2) :
    extract A j ≫ (series A).map (Large.simplex (Delta.point b)).op =
      project A ((spineEdge j).app b) := by
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro x
  exact (x.2 j).property b

def components (A : Rows (n+1)) (m : ℕ) :
    ∀ j : (line m).L, stringRow A m ⟶ (diagram (series A) m).left j := by
  rintro (j|j)
  · exact project A j
  exact extract A j

def fork (A : Rows (n+1)) (m : ℕ) : Strings (series A) m :=
  Multifork.ofι (diagram (series A) m) (stringRow A m) (components A m)
    (fun j => (commutes A j.1 j.2).trans (Category.comp_id _).symm)

theorem factor (h : Inner A) (j : (line m).L) :
    h.comparison m ≫ (fork A m).ι j = (cone (series A) m).ι j := by
  cases j with
  | inl l =>
    apply NatTrans.ext
    funext p
    apply ConcreteCategory.hom_ext
    intro x
    exact (over_of_good (h.planar (p := cons m p.unop) (k := 0) x) l).symm
  | inr l => rfl

end Spine

end
end WeakUnits.Geometry.Multi.Iteration
