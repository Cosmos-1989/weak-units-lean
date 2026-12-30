module
public import WeakUnits.SquareFactorOrder

@[expose] public section

/-! # The orbit descriptions separate all positive factors of a composable history -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders
variable {P : Rules} {Z : Three P}
variable {a b : Cell3 Z} {p q : List (Cell3 Z)} {l k : Steps3 Z} {K L : List Nat}

def classes (p : List (Cell3 Z)) := p.map Cell3.Presents

theorem presents_as_orbit (h : (model3 Z).presents a l) :
    Cell3.Presents a = orbit l := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact funext fun _ => propext (Cell3.presents_iff.trans orbit_iff.symm)

theorem block_classes (h : Blocks (model3 Z) l K p) :
    Blocks (orbitModel Z) l K (classes p) := by
  induction h with
  | one g r => exact .one g (presents_as_orbit r)
  | more g r _ ih => exact .more g (presents_as_orbit r) ih

theorem recover_classes (h : Blocks (model3 Z) l K p) (g : Blocks (model3 Z) k L q) :
    classes p = classes q ↔ p = q :=
  ((block_classes h).equality (block_classes g)).trans (h.equality g).symm

theorem faithful_products (f : Product (top3 Z) p a) (g : Product (top3 Z) q b) :
    classes p = classes q ↔ p = q := by
  obtain ⟨_,_,_,t⟩ := (top3 Z).product_iff.mp f
  obtain ⟨_,_,_,u⟩ := (top3 Z).product_iff.mp g
  exact recover_classes t u

theorem read_product (h : (model3 Z).presents a l) (f : Product (top3 Z) p a) :
    decomposes l (classes p) := by
  obtain ⟨_,_,t,u⟩ := (top3 Z).product_iff.mp f
  exact decomposes_iff.mpr ⟨_,_,(presents_as_orbit h).symm.trans (presents_as_orbit t),
    block_classes u⟩

end WeakUnits.Rewriting.Syntax
