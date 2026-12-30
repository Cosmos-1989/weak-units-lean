module
public import WeakUnits.AllStringLifts

@[expose] public section

/-! # Injectivity on strings implies reflection of refinement -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
open Theta.Positive

def coarser (a : StringOf x) (p : 1 < n) (j : Select n a.len) : StringOf x where
  len := n
  long := p
  rows := {
    get := fun h w => a.rows.get (j.strict _ _ _ w h) (j.map.bound _ w)
    split := fun h k w => a.rows.split (j.strict _ _ _ _ h) (j.strict _ _ _ w k)
      (j.map.bound _ w) }
  total := by
    have t {b c} (l : b < c) (u : c ≤ a.len) (v : b = 0) (w : c = a.len) :
        a.rows.get l u = x := by subst b; subst c; exact a.total
    exact t _ _ j.ends.1 j.ends.2

theorem coarser_refines (a : StringOf x) (p : 1 < n) (j : Select n a.len) :
    ColumnRefines (coarser a p j) a :=
  ⟨j,fun _ => rfl⟩

theorem reflects (h : Function.Injective (replace f (x := x))) (a b : StringOf x) :
    ColumnRefines (replace f a) (replace f b) ↔ ColumnRefines a b := by
  refine ⟨?_,compatible f⟩
  rintro ⟨j,k⟩
  have u : (replace f a).rows = (replace f (coarser b a.long j)).rows :=
    Blocks.ext k
  have ext {c d : StringOf (f.act x)} (s : c.len = d.len) (l : HEq c.rows d.rows) :
      c = d := by
    cases c; cases d
    rw [StringOf.mk.injEq]
    exact ⟨s,l⟩
  have p : a = coarser b a.long j := h (ext rfl (heq_of_eq u))
  exact p.symm ▸ coarser_refines b a.long j

end
end WeakUnits.Cells.Plane.Tiling
