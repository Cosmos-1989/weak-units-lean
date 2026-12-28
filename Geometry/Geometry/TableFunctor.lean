module
public import Geometry.MarkedRowDiagram
public import Geometry.DiagramPullback

@[expose] public section

/-! # The total presheaves of a vertex table as an outer diagram -/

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

namespace Total
variable (T : Table I C)

def action (u : Face l m) :
    Explicit.tagged (T.val m) ⟶ Explicit.tagged (T.val l) :=
  Explicit.desc (T.val m) fun z =>
    transform (T.pull u z) ≫ Explicit.inject (T.val l) (sub z u)

theorem on_summand (u : Face l m) (z : Names I m) :
    Explicit.inject (T.val m) z ≫ action T u =
      transform (T.pull u z) ≫ Explicit.inject (T.val l) (sub z u) :=
  Explicit.inject_desc _ _ _

theorem action_id (m : ℕ) : action T (Row.ord.one m) = 𝟙 _ := by
  apply Explicit.sum_ext
  intro z
  rw [on_summand, T.ident, Category.comp_id]
  exact NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem action_comp (u : Face l m) (v : Face k l) :
    action T u ≫ action T v = action T (Row.ord.mul v u) := by
  apply Explicit.sum_ext
  intro z
  rw [← Category.assoc,on_summand,Category.assoc,on_summand,← Category.assoc,
    Skeleton.compose,T.comp,on_summand]
  rfl

def diagram : OuterIndexᵒᵖ ⥤ Full C where
  obj m := simplicial (T.total m.unop.val)
  map u := action T u.unop
  map_id m := action_id T m.unop.val
  map_comp u v := (action_comp T u.unop v.unop).symm

end Total

end Rows

end
end WeakUnits.Geometry.Sites.MarkedCompletion
