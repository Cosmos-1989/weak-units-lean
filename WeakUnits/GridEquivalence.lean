module
public import WeakUnits.GridAssembly

@[expose] public section

/-! # All simultaneous horizontal rows of the selected nerve split as sums of products -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along)
open Theta.Positive.Rect (block)
open Pasting (Simp Map Arrow HEquiv)
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

theorem combine_one (x : (theta n).Obj) (k r : Nat) :
    Function.Injective (@((M.combine G h l k).val x).app r) := by
  rintro ⟨s,v⟩ ⟨t,u⟩ e
  have b : s = t := by
    funext j i
    apply M.one
    let f := Strings.vertex (block k x) j.val (Nat.le_of_lt_succ j.isLt)
    exact (M.vertex_assembly G h l s v i j).symm.trans
      ((congrArg ((F.nerve (l i)).res f) (congrArg Subtype.val (congrFun e i))).trans
        (M.vertex_assembly G h l t u i j))
  subst t
  have a : v = u := by
    funext ⟨i,j⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (M.column_assembly G h l s v i j).symm.trans
      ((congrArg ((F.nerve (l i)).res (column (block k x) j))
        (congrArg Subtype.val (congrFun e i))).trans (M.column_assembly G h l s u i j))
  cases a
  rfl

theorem combine_onto (x : (theta n).Obj) (k r : Nat)
    (v : ((M.selected G h l).obj (block k x)).obj r) :
    ∃ t, ((M.combine G h l k).val x).app t = v := by
  have a (i : I) := (M.grid_formula G h (l i) (block k x) (v i).val).mp (v i).property
  let s : Tags A l k := fun j i => (a i).choose.obj j.val (Nat.le_of_lt_succ j.isLt)
  let u : ((M.slots G l s).obj x).obj r := fun w => (a w.1).choose.col w.2
  exact ⟨⟨s,u⟩,funext fun i => Subtype.ext (a i).choose_spec.1⟩

theorem combine_weak (k : Nat) : (M.combine G h l k).Weak :=
  fun x => HEquiv.of_trivial (Pasting.TrivialFibration.of_bijective
    (M.combine_one G h l x k) (M.combine_onto G h l x k))

end Mark
end
end Family
end WeakUnits.Cells
