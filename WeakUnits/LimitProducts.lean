module
public import WeakUnits.PointwiseCones

@[expose] public section

/-! # Products of coherent limits and evaluation at an object -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

open Pasting.Families (pi)

variable {I : Type} (F : I → Diagram J)

def product : Diagram J where
  obj j := pi (fun i => (F i).obj j)
  res f := Families.map (fun i => (F i).res f)
  unit t := funext fun i => (F i).unit (t i)
  comp f g t := funext fun i => (F i).comp f g (t i)

def splitProduct : SimpIso (product F).limit (pi (fun i => (F i).limit)) where
  to :=
    { app := fun t i => ⟨fun p v => t.val p v i,fun u p v => congrFun (t.natural u p v) i⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun t => ⟨fun p v i => (t i).val p v,fun u p v => funext fun i => (t i).natural u p v⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

theorem product_eval (x : J.Obj) (k : ∀ i j, KanObject ((F i).obj j))
    (h : ∀ i, HEquiv ((F i).eval x)) : HEquiv ((product F).eval x) :=
  (HEquiv.of_iso (splitProduct F)).comp
    (Families.equiv h (fun i => limit_kan (k i)) (fun i => k i x))

end Diagram
end WeakUnits.Bar
