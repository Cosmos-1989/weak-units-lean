module
public import WeakUnits.TableReconstruction

@[expose] public section

/-! # Refinement by grouping columns and subdividing each row independently -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

/-- Successive horizontal products of the entries in a positive interval. -/
inductive SumTo (l u : Nat) (f : ∀ j, l ≤ j → j < u → Tile G) : Nat → Tile G → Prop
  | first (h : l < u) : SumTo l u f (l+1) (f l (Nat.le_refl _) h)
  | extend {i x y} (p : l < i) (q : i < u) :
    SumTo l u f i x → H x (f i (Nat.le_of_lt p) q) y → SumTo l u f (i+1) y

theorem SumTo.unique {f : ∀ j, l ≤ j → j < m → Tile G} (u : SumTo l m f k x)
    (v : SumTo l m f k y) : x = y := by
  induction u generalizing y with
  | first h =>
    cases v with
    | first => rfl
    | extend p => exact (Nat.lt_irrefl _ p).elim
  | extend p q u h ih =>
    cases v with
    | first => exact (Nat.lt_irrefl _ p).elim
    | extend _ _ v r =>
      rw [ih v] at h
      exact h.unique r

structure Select (m n : Nat) where
  map : Pasting.Arrow m n
  strict : Increasing map
  ends : Support.Ordinal.Active map

/-- For each source column and each target column that it covers,
a separate strictly increasing map selects the row boundaries. -/
structure Grouping (A B : Layout) where
  outer : Select A.width B.width
  inner : ∀ i j, Theta.Cross outer.map i j → Select (A.height i) (B.height j)

namespace Grouping
variable {a b : Table x} (f : Grouping a.layout b.layout)

def block (b : Table x) {L : Layout} (f : Grouping L b.layout)
    (i : Fin L.width) (k : Fin (L.height i)) (j : Nat)
    (p : f.outer.map.atV i.val (Nat.le_of_lt i.isLt) ≤ j)
    (q : j < f.outer.map.atV (i.val+1) i.isLt) : Tile G :=
  let t : Fin b.layout.width := ⟨j,Nat.lt_of_lt_of_le q (f.outer.map.bound _ i.isLt)⟩
  let g := f.inner i t ⟨p,q⟩
  (b.rows t).get (g.strict.step k) (g.map.bound _ k.isLt)

def Matches (a b : Table x) (f : Grouping a.layout b.layout) :=
  ∀ i k, SumTo (f.outer.map.atV i.val (Nat.le_of_lt i.isLt))
    (f.outer.map.atV (i.val+1) i.isLt) (block b f i k)
    (f.outer.map.atV (i.val+1) i.isLt) ((a.rows i).single k)

end Grouping

def Refines (a b : Table x) := ∃ f, Grouping.Matches a b f

end
end WeakUnits.Cells.Plane.Tiling
