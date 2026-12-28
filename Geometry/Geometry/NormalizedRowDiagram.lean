module
public import Geometry.EmptyStringComparison

@[expose] public section

/-! # A natural span to the normalized table with equivalences on all summands -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Rows
open Rect.Prolong.Tables
open Family (completedAt)
variable {m l k : ℕ} (F : J → PositiveDiagram n) {q : I → I → J}
  (D : MarkedTable (Family.tags F) q)

def normalizeRow (m : ℕ) :
    ∐ completedAt (terms F q m) ⟶ Explicit.tagged (D.table.val m) :=
  Sigma.desc fun z => leg F q z ≫ Explicit.inject (D.table.val m) z

theorem normalize_inj (z : Names I m) :
    Sigma.ι (completedAt (terms F q m)) z ≫ normalizeRow F D m =
      leg F q z ≫ Explicit.inject (D.table.val m) z :=
  Sigma.ι_comp_desc _ _

theorem normalize_eq (m : ℕ) :
    normalizeRow F D m =
      Limits.Sigma.map (g := completedAt (terms F q m)) (f := Explicit.terms (D.table.val m))
        (leg F q) ≫ (Explicit.sumIso (D.table.val m)).inv := by
  rw [Iso.eq_comp_inv]
  apply Sigma.hom_ext
  intro z
  erw [← Category.assoc,normalize_inj,Category.assoc,Explicit.sum_injection,Sigma.ι_map]
  rfl

private theorem pasted {A B E G R S : Full C} (i : A ⟶ B) (j : E ⟶ G) (p : R ⟶ S)
    (f : B ⟶ G) (g : G ⟶ S) (d : B ⟶ R)
    (a : A ⟶ E) (b : E ⟶ S) (c : A ⟶ R)
    (x : i ≫ f = a ≫ j) (y : j ≫ g = b) (z : i ≫ d = c)
    (w : a ≫ b = c ≫ p) : i ≫ f ≫ g = i ≫ d ≫ p := by
  rw [← Category.assoc, x, Category.assoc, y, ← Category.assoc, z, w]

theorem normalize_face (u : Face l m) :
    splitMap F D u ≫ normalizeRow F D l = normalizeRow F D m ≫ Total.action D.table u := by
  apply Sigma.hom_ext
  intro z
  refine pasted _ (Sigma.ι (completedAt (terms F q l)) (sub z u)) _ _ _ _
    ((realization n).map (arrow F D u z)) _ _
    (Family.mapped_inj (F := terms F q m) (G := terms F q l)
      (fun z => sub z u) (arrow F D u) z)
    (normalize_inj F D (sub z u)) (normalize_inj F D z) ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ Explicit.inject (D.table.val l) (sub z u))
      (leg_natural F D u z)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun t => leg F q z ≫ t) (Total.on_summand D.table u z).symm).trans
          (Category.assoc _ _ _).symm)))

def toTable : splitDiagram F D ⟶ Total.diagram D.table where
  app m := normalizeRow F D m.unop.val
  naturality _ _ u := normalize_face F D u.unop

theorem normalized_complete (m : ℕ) : Complete (simplicial (D.table.total m)) :=
  (complete_iff _).mpr (Sums.complete_sum (Y := D.table.val m) (D.complete m))

theorem normalized_weak (h : ProductCompatible (Family.tags F)) (m : ℕ) :
    pointwise _ (normalizeRow F D m) := by
  rw [normalize_eq]
  refine Families.pointwise_comp (Families.sum_weak (X := completedAt (terms F q m))
    (Y := Explicit.terms (D.table.val m)) (leg F q)
    (fun i => MarkedCompletion.complete (terms F q m i).marking)
    (fun i => (complete_iff _).mpr (D.complete m i)) (fun z => leg_weak F h z)) ?_
  exact Families.pointwise_iso (Explicit.sumIso (D.table.val m)).symm

theorem toTable_weak (h : ProductCompatible (Family.tags F)) (m : OuterIndexᵒᵖ) :
    pointwise _ ((toTable F D).app m) :=
  normalized_weak F D h m.unop.val

end Rows

end
end WeakUnits.Geometry.Sites.MarkedCompletion
