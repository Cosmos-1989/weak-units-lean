module
public import WeakUnits.IndexedLocalization
public import WeakUnits.DiagonalVerticalTest

@[expose] public section

/-! # The unresolved diagonal computes the same family over every label presheaf -/
namespace WeakUnits.Theta.Bisimplex.Total.Families.IndexedFamily
open Pasting
open Ordinary (Relative)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {B : Bases J C}

open Positive.Row (replace replace_natural replace_equiv)

def includeDiagonal (M : IndexedFamily B LocallyConstant) :
    Transform M.diagonal M.resolve.diagonal where
  val i := diagMap (replace (M.rows.obj i))
  natural a t := SmallObject.apply_eq (replace_natural (M.rows.res a)).symm t

theorem over_diagonal (M : IndexedFamily B LocallyConstant) :
    (includeDiagonal M).thenMap M.resolve.project = M.project :=
  Transform.ext fun i _ t => SmallObject.apply_eq (covers (M.proj i)) t

theorem include_weak (M : IndexedFamily B LocallyConstant) (i : C.Obj) :
    WeakMap ((includeDiagonal M).val i) :=
  diagonal_weak _ fun t => (weakMap_iff _).mpr (KanTest.of_equiv (replace_equiv _ t))

variable {M N : IndexedFamily B LocallyConstant}

theorem natural_diagonal (f : M.Hom N) :
    (map f).thenMap (includeDiagonal N) =
      (includeDiagonal M).thenMap (map (resolvedMap f)) :=
  Transform.ext fun i _ t => SmallObject.apply_eq (replace_natural (f.val i)).symm t

end
end WeakUnits.Theta.Bisimplex.Total.Families.IndexedFamily
