module
public import WeakUnits.PlaneProducts

@[expose] public section

/-! # Faces determine the domains of planar composition -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {L : Layer A.next} {x y z w t : Piece L}

namespace Piece

abbrev src (x : Piece L) : Piece A := ⟨x.wall.wall,x.wall.src⟩
abbrev tgt (x : Piece L) : Piece A := ⟨x.wall.wall,x.wall.tgt⟩

end Piece

namespace Product

theorem faces (p : Product L i x y z) (k : i.val < d) :
    Product A i x.src y.src z.src ∧ Product A i x.tgt y.tgt z.tgt := by
  cases p with
  | join p =>
    cases p with
    | low q => exact ⟨.join q _ _,.join q _ _⟩
    | top t => exact (Nat.ne_of_lt k t).elim

theorem ends (p : Product L i x y z) (k : i.val = d) :
    z.src = x.src ∧ x.tgt = y.src ∧ z.tgt = y.tgt := by
  cases p with
  | join p =>
    cases p with
    | low q => exact (Nat.ne_of_lt (S.below q) k).elim
    | top => exact ⟨rfl,rfl,rfl⟩

theorem along (k : i.val = d) (e : x.tgt = y.src) : ∃ z, Product L i x y z := by
  rcases x with ⟨⟨a,r,s⟩,x⟩
  rcases y with ⟨⟨b,t,u⟩,y⟩
  change (⟨a,s⟩ : Piece A) = ⟨b,t⟩ at e
  cases e
  exact ⟨_,.join (Layer.Join.top k r s u) x y⟩

theorem under {a : Piece A} (p : Product A i x.src y.src a) : ∃ z, Product L i x y z := by
  rcases x with ⟨⟨b,r,s⟩,x⟩
  rcases y with ⟨⟨c,t,u⟩,y⟩
  cases p with
  | join p => exact ⟨_,.join (low p r s t u) x y⟩

theorem line {x y z : Piece U} (p : H x y z) :
    z.src = x.src ∧ x.tgt = y.src ∧ z.tgt = y.tgt := p.ends rfl

theorem vertical {x y z : Piece V} (p : Vt x y z) :
    z.src = x.src ∧ x.tgt = y.src ∧ z.tgt = y.tgt := p.ends rfl

theorem horizontal {x y z : Piece V} (p : H x y z) :
    H x.src y.src z.src ∧ H x.tgt y.tgt z.tgt := p.faces (by decide)

theorem across {x y : Piece V} (e : x.src.tgt = y.src.src) : ∃ z, H x y z := by
  obtain ⟨_,p⟩ := along (i := 0) rfl e
  exact under p

theorem down {x y : Piece V} (e : x.tgt = y.src) : ∃ z, Vt x y z := along rfl e

end Product

end
end WeakUnits.Cells.Plane
