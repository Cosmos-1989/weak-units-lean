module
public import WeakUnits.RealizedOrdinaryCategory

@[expose] public section

/-! # Equivalence of objects is ordinary isomorphism with original cells as witnesses -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open RealizedProduct (Same)
open Pasting.Translation (on_equal on_equal')
variable (r : (step h A U).Recursive) {i j k l : A.X a}

namespace Classes

theorem composite_one (p : U.layer.X (bd i j)) (q : U.layer.X (bd j i)) :
    product D (arrow U p) (arrow U q) = identity D r i ↔
      UnitCell h U (U.layer.op (high h i j i) p q) := by
  rw [product_arrow D r]
  exact is_unit D r _

theorem represented_iso (b : Ordinary.Iso (category D r) i j) :
    ∃ p : U.layer.X (bd i j), ∃ q : U.layer.X (bd j i),
      arrow U p = b.to ∧ arrow U q = b.inv ∧
      UnitCell h U (U.layer.op (high h i j i) p q) ∧
      UnitCell h U (U.layer.op (high h j i j) q p) := by
  obtain ⟨p,e⟩ := onto U i j b.to
  obtain ⟨q,f⟩ := onto U j i b.inv
  refine ⟨p,q,e,f,(composite_one D r p q).mp ?_,(composite_one D r q p).mp ?_⟩
  · rw [e,f]
    exact b.unit
  rw [e,f]
  exact b.counit

theorem iso_iff (i j : A.X a) :
    Nonempty (Ordinary.Iso (category D r) i j) ↔ equivalent (step h A U) a i j := by
  constructor
  · rintro ⟨b⟩
    obtain ⟨p,q,_,_,l,m⟩ := represented_iso D r b
    exact ⟨p,q,l,m⟩
  rintro ⟨p,q,l,m⟩
  exact ⟨⟨arrow U p,arrow U q,(composite_one D r p q).mpr l,(composite_one D r q p).mpr m⟩⟩

end Classes

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
