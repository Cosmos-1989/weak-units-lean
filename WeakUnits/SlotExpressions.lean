module
public import WeakUnits.RegisteredProduct
public import WeakUnits.RegionAssembly

@[expose] public section

/-! # Leaf tags for expressions built from actual lower products -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

open Assembly
variable {I : Type} {b₀ : I → Cell3 Z} {S T : I → Prop} {X Y : Assembly Z}
  {m l : (I → Cell3 Z) → Cell3 Z}

/-- A planar expression in the selected slots. Each occurrence in the
syntax keeps its own leaf tag, including when two input arrows coincide. -/
inductive Expression (b₀ : I → Cell3 Z) :
    (I → Prop) → ((I → Cell3 Z) → Cell3 Z) → Assembly Z → Type 1
  | idle (a : Cell3 Z) (h : a.count = 0) :
      Expression b₀ (fun _ => False) (fun _ => a) (display a)
  | slot (i : I) :
      Expression b₀ (fun j => j = i) (fun s => s i) (display (b₀ i))
  | pair {S T : I → Prop} {X Y : Assembly Z} {m l : (I → Cell3 Z) → Cell3 Z}
      (d : Axis) (p : Expression b₀ S m X) (q : Expression b₀ T l Y)
      (e : Fits d X Y) (dis : ∀ i, S i → T i → False) :
      Expression b₀ (fun i => S i ∨ T i) (fun s => d.lower (m s) (l s)) (join d X Y e)

namespace Expression

def tag (p : Expression b₀ S m X) : ∀ i, S i → Event (b₀ i) → X.Event := by
  classical
  induction p with
  | idle => exact fun _ e => False.elim e
  | slot k => exact fun _ e => by cases e; exact id
  | @pair S T X Y m l d p q e dis f g =>
    exact fun i h x => if k : S i then .inl (f i k x) else .inr (g i (h.resolve_left k) x)

theorem value (p : Expression b₀ S m X) : m b₀ = X.arrow := by
  induction p with
  | idle | slot => rfl
  | @pair S T X Y m l d _ _ _ _ u v =>
    change d.lower (m b₀) (l b₀) = d.lower X.arrow Y.arrow
    rw [u,v]

def regions (p : Expression b₀ S m X) : (spaceBook Z).Regions X.arrow b₀ S m := by
  induction p with
  | idle a h => exact Book.Regions.none _ h
  | slot i => exact Book.Regions.one _ _ i
  | @pair S T X Y m l d p q e dis u v =>
    exact u.add v (Classical.choice (pair_space (d := d) e)) dis

end Expression

end Register
end
end WeakUnits.Rewriting.Marked
