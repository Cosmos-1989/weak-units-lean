module
public import WeakUnits.IntervalCellGlue

@[expose] public section

/-! # Relative extension of a family of marked horizontal intervals -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Tile
open Repeat Axis
variable {i : Fin (m+1)} {t : Delta n 1} {u : Delta n m} {r : Nat}
variable {V : Part T} {u₀ : Hom (Prism m V.obj) Z} {b₀ : Hom (tensor m T) Z}

theorem fill (d : CSS.Complete Z) (s : Saturated Z) (e : Good u₀) {r : Nat}
    (h : r ≤ m+1) (g : Patch r u₀ b₀) : Nonempty (Patch 0 u₀ b₀) := by
  induction r with
  | zero => exact ⟨g⟩
  | succ r ih =>
    let i : Fin (m+1) := ⟨r, by omega⟩
    obtain ⟨w⟩ := cell (i := i) d s g e
    exact ih (by omega) w.grow

def whole (g : Patch 0 u₀ b₀) : Hom (Prism m T) Z where
  app x := g.app x.1 x.2.1 (fun _ _ => Nat.zero_le _) x.2.2
  nat b s x := g.nat b.1 s x.1 x.2.1 (fun _ _ => Nat.zero_le _) x.2.2

theorem extend (d : CSS.Complete Z) (s : Saturated Z) (e : Good u₀)
    (h : ∀ {n k} (u : Delta n m) (x : V.obj.pt () k),
    b₀.app (p := key n) (k := k) (u,x.val) = u₀.app (p := key n) (k := k) (atTime 0 n,u,x)) :
    ∃ w : Hom (Prism m T) Z, Good w ∧
      (∀ {n k} (t : Delta n 1) (u : Delta n m) (x : V.obj.pt () k),
        w.app (p := key n) (k := k) (t,u,x.val) = u₀.app (p := key n) (k := k) (t,u,x)) ∧
      ∀ {n k} (u : Delta n m) (x : T.pt () k),
        w.app (p := key n) (k := k) (atTime 0 n,u,x) = b₀.app (p := key n) (k := k) (u,x) := by
  obtain ⟨g⟩ := fill d s e (Nat.le_refl _) (start h)
  exact ⟨whole g,fun j x => g.mark j _ x,fun t u x => g.wall t u _ x,fun u x => g.base u _ x⟩

end Tile

end MG

end
end WeakUnits.Rezk.Kan
