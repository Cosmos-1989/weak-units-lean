module
public import Geometry.RecursiveTupleSquare

@[expose] public section

/-! # A tuple fibre is the pullback over its named endpoints -/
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
namespace Ends
open Spine
variable (h : Inner A) (t : Tuple (expand A) m)

variable (S : PullbackCone (endpoints h m) (named h t))

theorem over {p : (Axis n)ᵒᵖ} (x : S.pt.obj.obj p) :
    Over (expand A) t (p := p.unop) (k := 0) (S.fst.hom.app p x) := by
  intro i
  have e := congrArg (fun f => f.hom) S.condition
  exact congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app e p) x) i

def induced : S.pt ⟶ piece h t :=
  homMk {
    app _ := ↾fun x => ⟨_,over h t S x⟩
    naturality := by
      intro p q f
      apply ConcreteCategory.hom_ext
      intro x
      have e := ConcreteCategory.congr_hom (S.fst.hom.naturality f) x
      exact Subtype.ext e }

theorem cancel {Y : Models n} {u v : Y ⟶ piece h t}
    (e : u ≫ includePiece h t = v ≫ includePiece h t) : u = v := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro x
  exact Subtype.ext (ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f => f.hom) e) p) x)

/-- At length one this is the hom object of the recursive definition.
No assumption on the existence of general pullbacks is needed. -/
theorem pullback :
    IsPullback (includePiece h t) (erase (piece h t)) (endpoints h m) (named h t) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (square h t) (induced h t)
    (fun _ => rfl) (fun _ => (terminal n).hom_ext _ _) (fun _ _ e _ => cancel h t e))

end Ends
end
end WeakUnits.Geometry.Multi.Iteration
