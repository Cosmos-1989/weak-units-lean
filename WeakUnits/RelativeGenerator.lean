module
public import WeakUnits.RepresentativeComposition
public import WeakUnits.FreeComparison

@[expose] public section

/-! # Functorial representative preserving and detecting the Dwyer–Kan equivalences -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

open Cellular Erasure
open Theta.SmallObject
open Theta.Positive.Realization.Completion
namespace Replacement

open Representative (W₄ Morphism)
open Theta.Positive.Realization (Pointwise)
open Cells (StrictMap)

def lift {X Y : Pre (theta 4)} (a : W₄ X) (b : W₄ Y) (f : Transform X Y) :
    Morphism (representative a) (representative b) :=
  ⟨map f,(preserves f).map,(preserves f).volumes⟩

variable (a : W₄ X) (b : W₄ Y) (c : W₄ Z) (f : Transform X Y) (g : Transform Y Z)

theorem induced : Induced (lift a b f).gen (map f) := (preserves f).induced

theorem lift_id :
    lift a a (Transform.id X) = Morphism.id (representative a) :=
  Morphism.unique _ (id X) (induced _ _ _) ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem lift_seq : lift a c (f.thenMap g) = (lift a b f).seq (lift b c g) :=
  Morphism.unique _ (seq f g) (induced _ _ _) ((induced a b f).seq (induced b c g))

theorem unital : StrictMap.Unital (lift a b f).strict :=
  Representative.Above.unital (complete X).complete (lift a b f).above (complete Y).complete

theorem criterion : Pointwise f ↔ StrictMap.Weak (lift a b f).strict :=
  (show Pointwise f ↔ Theta.Positive.Realization.Local f from
    ⟨fun h => Theta.Positive.Realization.Pointwise.local h,fun h => h.pointwise a.1 b.1⟩).trans
      ((local_iff f).trans (Representative.Above.criterion (complete X).complete
        (lift a b f).above (complete Y).complete))

def models : Ordinary.Relative.{1,0} where
  Obj := {T : Pre (theta 4) // W₄ T}
  Hom X Y := Transform X.val Y.val
  one _ := Transform.id _
  mul f g := f.thenMap g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := Pointwise f

def Q : Ordinary.RelFun models Cells.FreeComparison.ambient.{0} where
  obj U := ⟨(representative U.property).model,(representative U.property).coherent (complete _).complete⟩
  map {U V} f := ⟨(lift U.property V.property f).strict,unital _ _ f⟩
  one U := Subtype.ext ((congrArg Morphism.strict (lift_id U.property)).trans (Morphism.strict_id _))
  mul {U V W} f g := Subtype.ext ((congrArg Morphism.strict
    (lift_seq U.property V.property W.property f g)).trans (Morphism.strict_seq _ _))
  weak {U V} f := (criterion U.property V.property f).mp
end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
