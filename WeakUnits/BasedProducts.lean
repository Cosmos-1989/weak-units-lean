module
public import WeakUnits.RegisteredProduct
public import WeakUnits.RegisteredSchedule

@[expose] public section

/-! # Disjoint unions at prescribed endpoints for both products in the free three-category -/

namespace WeakUnits.Rewriting.Computad
open Cube Marked Orders Histories Words Factorizations Cutting
open Marked.Register (Event history represents display)
variable {P : Rules} {Z : Three P} {C : Computad Z}
    {x y z : C.graph.Obj}
noncomputable section
namespace Occurrences

open Register (ProductOrder)

theorem horizontal (a : C.Top x y) (b : C.Top y z) :
    let c := C.horizontal₃ a b
    ∃ f : E a ⊕ E b → E c,
      ProductOrder (a := a.val) (b := b.val) (d := .horizontal) trivial c.val f ∧
      ∀ g, Assembly.Change (Register.combined (a := a.val) (b := b.val) (d := .horizontal)
        trivial) (display c.val) g → g = f :=
  Register.product_unique (a := a.val) (b := b.val) (d := .horizontal) trivial rfl

theorem vertical (a b : C.Top x y) (e : C.output (C.src a) = C.input (C.src b)) :
    let c := C.vertical₃ a b e
    let g : Axis.vertical.Fits a.val.src b.val.src := congrArg Incidence.Arrow.word e
    ∃ f : E a ⊕ E b → E c,
      ProductOrder (a := a.val) (b := b.val) (d := .vertical) g c.val f ∧
      ∀ v, Assembly.Change (Register.combined (a := a.val) (b := b.val) (d := .vertical)
        g) (display c.val) v → v = f :=
  Register.product_unique (a := a.val) (b := b.val) (d := .vertical)
    (congrArg Incidence.Arrow.word e) rfl

theorem identity (a : C.Two x y) : ∀ _ : E (C.id₃ a), False :=
  (schedule _).idle.mp rfl

theorem identity_iff (a : C.Top x y) :
    a = C.id₃ (C.src a) ↔ ∀ _ : E a, False := (schedule a).idle

/-- Compatibility of any lower product in §4 with changes of both readings. -/
theorem refinement {i j : C.graph.Obj} {a : C.Top x y} {b : C.Top i j}
    {d : Axis} (fit : d.Fits a.val.src b.val.src) (m : (spaceBook Z).Pairing d.lower a.val b.val)
    {X Y : Assembly Z} (u : X.arrow = a.val) (v : Y.arrow = b.val)
    (e : Assembly.Fits d X Y) :
    Register.indexAt (Assembly.join d X Y e) (d.lower a.val b.val)
        (congr (congrArg d.lower u) v) =
      m.name ∘ Sum.map (Register.indexAt X a.val u) (Register.indexAt Y b.val v) :=
  (Register.changes _ _ _).coherent
    ((Assembly.Change.under d e (z := display a.val) (t := display b.val) fit
      (Register.changes X a.val u) (Register.changes Y b.val v)).thenDo
        (Register.change_of_pairing fit m))

end Occurrences
end
end WeakUnits.Rewriting.Computad
