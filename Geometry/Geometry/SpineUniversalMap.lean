module
public import Geometry.SpineProjections

@[expose] public section

/-! # Constructing the universal map from every compatible family of edges -/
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
variable {P : Rows n} (h : Inner A) (L : Strings (series A) m)

theorem separate {p : (Axis n)ᵒᵖ} (x y : (stringRow A m).obj p)
    (u : ∀ j : Fin (m+1), x.1 j = y.1 j)
    (v : ∀ j : Fin m, (x.2 j).val = (y.2 j).val) : x = y := by
  obtain ⟨a,f⟩ := x
  obtain ⟨b,g⟩ := y
  obtain rfl : a = b := funext u
  exact congrArg (Sigma.mk a) (funext fun j => Subtype.ext (v j))

def assignment (h : Inner A) (L : Strings (series A) m) (j : Fin (m+1)) :
    L.pt ⟶ (Functor.const (Axis n)ᵒᵖ).obj (vertices (Z A)) :=
  have := (iso_iff (Z A)).mp h.zero
  Strings.point L j ≫ inv (collapse (Z A))

theorem assignment_eq (j : Fin (m+1)) :
    assignment h L j ≫ collapse (Z A) = Strings.point L j := by
  have := (iso_iff (Z A)).mp h.zero
  change (Strings.point L j ≫ inv (collapse (Z A))) ≫ collapse (Z A) = _
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

def tupleOf (h : Inner A) (L : Strings (series A) m)
    {p : (Axis n)ᵒᵖ} (x : L.pt.obj p) : Tuple (expand A) m :=
  fun j => (assignment h L j).app p x

theorem over {p : (Axis n)ᵒᵖ} (x : L.pt.obj p) (j : Fin m) :
    Over (expand A) (tupleOf h L x ∘ (spineEdge j).app)
      (p := p.unop) (k := 0) ((Strings.edge L j).app p x) := by
  intro b
  have e := (Strings.incidence L j b).trans (assignment_eq h L _).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e p) x

def universal (h : Inner A) (L : Strings (series A) m) : L.pt ⟶ stringRow A m where
  app p := ↾fun x => ⟨tupleOf h L x,fun j => ⟨_,over h L x j⟩⟩
  naturality := by
    intro p q f
    apply ConcreteCategory.hom_ext
    intro x
    apply separate
    · intro j
      exact ConcreteCategory.congr_hom ((assignment h L j).naturality f) x
    intro j
    exact ConcreteCategory.congr_hom ((Strings.edge L j).naturality f) x

theorem universal_fac (i : (line m).L) :
    universal h L ≫ (fork A m).ι i = L.ι i := by
  cases i with
  | inl j => exact assignment_eq h L j
  | inr j => rfl

end Spine
end
end WeakUnits.Geometry.Multi.Iteration
