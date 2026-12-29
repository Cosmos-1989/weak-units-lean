module
public import WeakUnits.GlobalFullSubcategories

@[expose] public section

/-! # Removing a redundant object condition in a full relative subcategory -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Ordinary (Relative RelFun)
open Theta.Direct.Grid (Global)
noncomputable section

namespace Nested
variable {J : Relative.{1,0}} {R S : J.Obj → Prop}
open Coreflection (full)

def twice (J : Relative.{1,0}) (R S : J.Obj → Prop) :=
  full (full J R) (fun x => S x.val)

def gather (J : Relative.{1,0}) {R S : J.Obj → Prop} (h : ∀ x, S x → R x) :
    RelFun (full J S) (twice J R S) where
  obj x := ⟨⟨x.val,h _ x.property⟩,x.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ := id

def forget (J : Relative.{1,0}) (R S : J.Obj → Prop) :
    RelFun (twice J R S) (full J S) where
  obj x := ⟨x.val.val,x.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ := id

theorem equivalence (J : Relative.{1,0}) {R S : J.Obj → Prop} (h : ∀ x, S x → R x) :
    Global (gather J h) (forget J R S) :=
  Global.by_identity rfl rfl

end Nested

end
end WeakUnits.Theta.Positive.Rect.Algebra
