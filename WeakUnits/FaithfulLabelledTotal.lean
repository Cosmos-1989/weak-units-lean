module
public import WeakUnits.FaithfulDiagonal
public import WeakUnits.LabelledSystemLocalization

@[expose] public section

/-! # Faithfulness of the total diagram on labelled families with variable base -/
namespace WeakUnits.Theta.Bisimplex
open Pasting
open Ordinary (Relative RelFun)
noncomputable section
variable {m n k : Nat}

namespace Total.Families
variable {C : Cat} {J : Relative.{1,0}} {B : Bases J C}

theorem resolved_faithful {M N : IndexedFamily B LocallyConstant} :
    Function.Injective (IndexedFamily.resolvedMap (M := M) (N := N)) := by
  intro f g e
  exact IndexedFamily.Hom.ext (congrArg (fun a : M.resolve.Hom N.resolve => a.base) e)
    fun i => replace_faithful (congrArg (fun a : M.resolve.Hom N.resolve => a.val i) e)

theorem diagonal_injective {M N : IndexedFamily B Ready} :
    Function.Injective (IndexedFamily.induced (M := M) (N := N)) := by
  intro f g e
  exact IndexedFamily.Hom.ext (congrArg Family.Hom.base e) fun i =>
    diagonal_faithful (congrArg (fun a => (Family.Hom.val a).val i) e)

theorem total_injective {M N : Labels.System B} :
    Function.Injective ((Labels.familyOf B).map (a := M) (b := N)) := by
  intro f g e
  exact Labels.System.faithful (resolved_faithful (diagonal_injective e))

end Total.Families
end
end WeakUnits.Theta.Bisimplex
