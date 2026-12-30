module
public import WeakUnits.BinaryRoots

@[expose] public section

/-! # Lifting a route of cuts by ternary strings and squares -/
namespace WeakUnits.Cells.Native.RootGraph
open Obstruction
variable {B : Type} {d : Nat} {S : Signature B d} {A : Layer S} {G : B → Type}

/-- Only the elementary pure shapes and their arrows are required here.
No common refinement of *arbitrary* subdivisions is assumed. -/
structure Display (A : Layer S) where
  Obj : Type
  arrow : Obj → Obj → Type
  total : Obj → Sigma A.X
  active : ∀ {u v}, arrow u v → total u = total v
  binary : Cut A → Obj
  value : ∀ v, total (binary v) = v.total
  cut : ∀ z, ∃ v, Nonempty (arrow (binary v) z)
  join : ∀ {v w}, Move v w → ∃ z, Nonempty (arrow (binary v) z) ∧ Nonempty (arrow (binary w) z)

namespace Display
variable (D : Display A)

def Over (x : Sigma A.X) := {p : D.Obj // D.total p = x}
def edge {x} (p q : D.Over x) := D.arrow p.val q.val

theorem step {x} (u : D.Over x) {v w : Cut A} (e : D.total (D.binary v) = x)
    (k : D.total (D.binary w) = x) (r : Nonempty (Route D.edge u ⟨_,e⟩)) (h : Move v w) :
    Nonempty (Route D.edge u ⟨_,k⟩) := by
  obtain ⟨p⟩ := r
  obtain ⟨z,⟨a⟩,⟨b⟩⟩ := D.join h
  let t : D.Over x := ⟨z,(D.active a).symm.trans e⟩
  exact ⟨.prev (Route.next (z := t) p a) b⟩

theorem follow {x} {v w : Cut A} (e : D.total (D.binary v) = x)
    (k : D.total (D.binary w) = x) (r : Route Move v w) :
    Nonempty (Route D.edge (⟨_,e⟩ : D.Over x) ⟨_,k⟩) := by
  induction r with
  | start => exact ⟨.start⟩
  | @next b c _ h ih =>
    have l := (D.value b).trans (h.same.trans ((D.value c).symm.trans k))
    exact D.step _ l k (ih l) h
  | @prev b c _ h ih =>
    have l := (D.value b).trans (h.same.symm.trans ((D.value c).symm.trans k))
    obtain ⟨p⟩ := ih l
    obtain ⟨z,⟨a⟩,⟨b⟩⟩ := D.join h
    let t : D.Over x := ⟨z,(D.active a).symm.trans k⟩
    exact ⟨.prev (Route.next (z := t) p b) a⟩

end Display

end WeakUnits.Cells.Native.RootGraph
