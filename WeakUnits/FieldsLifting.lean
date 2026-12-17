module
public import WeakUnits.FibreProduct
public import WeakUnits.VerticalFibration

@[expose] public section

/-! # Lifting families of arrows while their endpoints vary -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B R : Simp}

namespace Over
variable {P Q T D : Over Z} {a : Hom P Q} {b : Hom Q T}

namespace Fields
variable {I : Type} {F : I → Over Z} (r : I → Map X Z)

theorem kan (h : ∀ i, KanFibration (F i).proj) : KanFibration (product r F).proj := by
  intro K U V u w c d e
  let x (i) : PartialMap U (F i).space :=
    ⟨fun t l => (c.val t l).item i,fun v t l => congrArg (fun z => Record.item z i) (c.natural v t l)⟩
  have lift (i) := h i u w (x i) (d.post (r i)) (PartialMap.ext fun t l =>
    ((c.val t l).fits i).trans (congrArg (r i).app (val_eq e t l)))
  exact ⟨⟨fun t l => ⟨d.val t l,fun i => (lift i).choose.val t l,
      fun i => val_eq (lift i).choose_spec.2 t l⟩,
    fun v t l => Record.ext (d.natural v t l) (fun i => (lift i).choose.natural v t l)⟩,
    PartialMap.ext fun t l => Record.ext (val_eq e t l).symm
      (fun i => val_eq (lift i).choose_spec.1 t l),rfl⟩

end Fields
end Over
end WeakUnits.Pasting
