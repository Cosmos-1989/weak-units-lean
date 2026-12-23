module
public import WeakUnits.PanelTotals

@[expose] public section

/-! # Horizontal products on arbitrary nonempty intervals of columns -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

abbrev run (s : Label G X) (p : l < u) (q : u ≤ X.outer.len) : Line G :=
  ⟨_,s.val.read (by decide) l u p q (Native.String.full X l u)⟩

def slice (s : Label G X) (p : l < u) (q : u ≤ X.outer.len) := cellOf (run s p q)

theorem total_eq (s : Label G X) :
    slice s X.positive (Nat.le_refl _) = product s := rfl

theorem interval (s : Label G X) (p : l < m) (q : m < u) (v : u ≤ X.outer.len) :
    H (slice s p (Nat.le_trans (Nat.le_of_lt q) v)) (slice s q v)
      (slice s (Nat.lt_trans p q) v) := by
  have t : H (run s p (Nat.le_trans (Nat.le_of_lt q) v)) (run s q v)
      (run s (Nat.lt_trans p q) v) := by
    unfold run
    have h := s.val.split (by decide) p q v (Native.String.full X l u)
    rw [← h]
    exact .join (high (by decide) _ _ _) _ _
  exact Band.multiply t (0 : Fin 1)

theorem one (s : Label G X) (k : Fin X.outer.len) :
    slice s (Nat.lt_succ_self k.val) k.isLt = result (X.slot k) (row s k) := by
  have e : run s (Nat.lt_succ_self k.val) k.isLt =
      (⟨_,s.val.entry k ⟨_,(X.slot k).pos⟩⟩ : Line G) :=
    congrArg (Piece.mk _ (A := headLayer (vertical G)))
      (s.val.singleton (by decide) k.isLt (Native.String.full X k.val (k.val+1)))
  exact congrArg (cellOf (G := G)) e

theorem end_pair (s : Label G X) (p : 0 < u) (q : u < X.outer.len) :
    H (slice s p (Nat.le_of_lt q)) (slice s q (Nat.le_refl _)) (product s) :=
  interval s p q (Nat.le_refl _)

theorem along (f : (theta 2).hom X.shape Y.shape) (v : (site 2).has f)
    (t : (Support.thetaSystem 2).active f) (s : Label G Y)
    (p : l < u) (q : u ≤ X.outer.len) :
    slice (restrict (X := X) (Y := Y) f v s) p q =
      slice s (v.1 _ _ (Nat.le_trans (Nat.le_of_lt p) q) q p) (Theta.Hom.outer f |>.bound _ q) := by
  apply congrArg (cellOf (G := G))
  apply congrArg (Piece.mk _)
  refine Native.String.along_read (N := vertical G) (by decide) f v s.val p q
    (Native.String.full X l u) (Native.String.full Y _ _) ?_
  intro j a b k w e c
  exact thetaGlobeActiveEq 1 (topGlobe 1).globe (Y.slot k).active
    ((Support.thetaSystem 1).active_mul (X.slot j).active (t.2 _ _ c))

end Panel

end
end WeakUnits.Cells.Plane
