module
public import WeakUnits.SheetCuts

@[expose] public section

/-! # Reading the route code of a single operation with two unary rectangles -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
open Band Panel
variable {G : U.Ends → Type} {x y z : Tile G} {D : Widths U} {m n : Nat}

def Constant (D : Widths U) (x : Tile G) (t : List Nat) :=
  ∀ i j r, reads D (bits D G) x i j r ↔ i < D.len x.src ∧ j < D.len x.tgt ∧ t = r

namespace Constant
variable {t : List Nat}

theorem single {w} (D : Widths U) (g : G w) : Constant D (Tile.symbol g) (bits D G ⟨_,g⟩) :=
  fun _ _ _ => reads_gen _ _ _

theorem prepend (p : Vt x y z) (a : Straight D n x) (b : Constant D y t) :
    Constant D z (silent n ++ t) := by
  intro i j r
  obtain ⟨s,e,u⟩ := p.vertical
  rw [reads_seq D _ p,s,u]
  constructor
  · rintro ⟨k,m,l,h,g,rfl⟩
    obtain ⟨i,rfl,rfl⟩ := a.read.mp h
    obtain ⟨_,j,rfl⟩ := (b _ _ _).mp g
    exact ⟨i,j,rfl⟩
  rintro ⟨l,h,rfl⟩
  exact ⟨i,_,_,a.read.mpr ⟨l,rfl,rfl⟩,
    (b _ _ _).mpr ⟨by rw [← e,a.boundary]; exact l,h,rfl⟩,rfl⟩

theorem append (p : Vt x y z) (a : Constant D x t) (b : Straight D n y) :
    Constant D z (t ++ silent n) := by
  intro i j r
  obtain ⟨s,e,u⟩ := p.vertical
  rw [reads_seq D _ p,s,u,b.boundary]
  constructor
  · rintro ⟨k,m,l,h,g,rfl⟩
    obtain ⟨v,rfl,rfl⟩ := b.read.mp g
    obtain ⟨w,_,rfl⟩ := (a _ _ _).mp h
    exact ⟨w,v,rfl⟩
  rintro ⟨l,h,rfl⟩
  exact ⟨j,_,_,(a _ _ _).mpr ⟨l,by rw [e]; exact h,rfl⟩,b.read.mpr ⟨h,rfl,rfl⟩,rfl⟩

end Constant

theorem atomic {w} (g : G w) : Seamless (Tile.symbol g) := by
  intro a b h
  have t : 1 = area a + area b := h.count (Arity.freeArity _ _)
  have := area_pos a
  have := area_pos b
  omega

theorem keeps_left (D : Widths U) (p : Vt x y z) (a : Seamless x) : Seamless z := by
  intro u v h
  obtain ⟨_,_,_,_,q,_⟩ := Seam.distribute D p h
  exact a q

theorem keeps_right (D : Widths U) (p : Vt x y z) (a : Seamless y) : Seamless z := by
  intro u v h
  obtain ⟨_,_,_,_,_,q,_⟩ := Seam.distribute D p h
  exact a q

end Paths

end
end WeakUnits.Cells.Plane
