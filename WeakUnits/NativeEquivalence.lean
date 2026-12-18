module
public import WeakUnits.NativeMaps

@[expose] public section

/-! # Detection of local equivalences by the completed positive nerve -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Labels (FamilyOf down Correct Related EquivAll)
open Realization (Pointwise)

variable {u} (e : StrictMap.Unital u)

variable (k : HomComparison U) (l : HomComparison V)
include e

theorem criterion₄ : EquivAll (keeps₄ e) ↔
    ∀ a, Function.Injective (u.four.val a) ∧ Function.Surjective (u.four.val a) :=
  Labels.last_layer (keeps₄ e)

theorem criterion_all : Pointwise (action e) ↔ EquivAll (keeps₀ e) :=
  ⟨fun w _ => w,fun w => w PUnit.unit⟩

include k l

theorem local_test : Pointwise (action e) ↔ StrictMap.LocalTest u := by
  rw [criterion_all e,criterion₀ e k l,criterion₁ e k l,criterion₂ e k l,
    criterion₃ e k l,criterion₄ e]
  exact ⟨fun ⟨a,b,c,d,f⟩ => ⟨a PUnit.unit,b,c,d,f⟩,
    fun t => ⟨fun _ => t.obj,t.one,t.two,t.three,t.four⟩⟩

theorem detects (c : Coherent U) (d : Coherent V) :
    Pointwise (action e) ↔ StrictMap.Weak u :=
  (local_test e k l).trans (StrictMap.weak_iff_test c d).symm

theorem local_iff (c : Coherent U) (d : Coherent V) :
    Realization.Local (action e) ↔ StrictMap.Weak u := by
  exact Iff.trans ⟨fun s => s.pointwise (is_complete _) (is_complete _),
    Realization.Pointwise.local⟩ (detects e k l c d)

end FourNerve
end Native
end
end WeakUnits.Cells
