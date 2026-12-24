module
public import WeakUnits.LiftedPanels

@[expose] public section

/-! # Relations on labelled words with an ordered colour for each boundary wire -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {C : Type} {G K L : U.Ends → Type} {D : Widths U}
    {x y z t u v : Tile G} {a b c r s : Tile K} {i₀ i₁ o₀ o₁ h k : List C}

namespace Wiring

abbrev Trace (C : Type) (K : U.Ends → Type) := List C → List C → Tile K → Prop

structure Gate (D : Widths U) (C : Type) (G K : U.Ends → Type) where
  gate : ∀ {w}, G w → List C → List C → K w → Prop
  legal : ∀ {w} {g : G w} {l m} {k : K w}, gate g l m k →
    l.length = D.len (Tile.symbol g).src ∧ m.length = D.len (Tile.symbol g).tgt

def Gate.flip (A : Gate D C G K) : Gate D C K G where
  gate a l m g := A.gate g l m a
  legal := fun e => A.legal e

inductive Tensor (P Q : Trace C K) : Trace C K where
  | mk {l r m s x y z} : P l m x → Q r s y → H x y z → Tensor P Q (l ++ r) (m ++ s) z

inductive Stack (P Q : Trace C K) : Trace C K where
  | mk {l m n x y z} : P l m x → Q m n y → Vt x y z → Stack P Q l n z

variable {P Q R T : Trace C K}

theorem tensor_assoc : Tensor (Tensor P Q) R = Tensor P (Tensor Q R) := by
  funext l m a
  apply propext
  constructor
  · rintro ⟨⟨u,v,p⟩,w,q⟩
    obtain ⟨_,i,j⟩ := h_assoc p q
    rw [List.append_assoc,List.append_assoc]
    exact .mk u (.mk v w i) j
  rintro ⟨u,⟨v,w,p⟩,q⟩
  obtain ⟨_,i,j⟩ := h_reverse p q
  rw [← List.append_assoc,← List.append_assoc]
  exact .mk (.mk u v i) w j

theorem stack_assoc : Stack (Stack P Q) R = Stack P (Stack Q R) := by
  funext l m a
  apply propext
  constructor
  · rintro ⟨⟨u,v,p⟩,w,q⟩
    obtain ⟨_,i,j⟩ := v_assoc p q
    exact .mk u (.mk v w i) j
  rintro ⟨u,⟨v,w,p⟩,q⟩
  obtain ⟨_,i,j⟩ := v_reverse p q
  exact .mk (.mk u v i) w j

structure Fits (D : Widths U) (x : Tile G) (P : Trace C K) : Prop where
  shape : ∀ {l m a}, P l m a → a.src = x.src ∧ a.tgt = x.tgt
  sizes : ∀ {l m a}, P l m a → l.length = D.len x.src ∧ m.length = D.len x.tgt

theorem Fits.stack (p : Vt x y z) (l : Fits D x P) (r : Fits D y Q) : Fits D z (Stack P Q) where
  shape := by
    rintro _ _ _ ⟨i,j,f⟩
    rw [f.vertical.1,f.vertical.2.2,p.vertical.1,p.vertical.2.2]
    exact ⟨(l.shape i).1,(r.shape j).2⟩
  sizes := by
    rintro _ _ _ ⟨i,j,f⟩
    rw [p.vertical.1,p.vertical.2.2]
    exact ⟨(l.sizes i).1,(r.sizes j).2⟩

theorem Fits.tensor (p : H x y z) (l : Fits D x P) (r : Fits D y Q) : Fits D z (Tensor P Q) where
  shape := by
    rintro _ _ _ ⟨i,j,f⟩
    obtain ⟨s,t⟩ := f.horizontal
    rw [(l.shape i).1,(r.shape j).1] at s
    rw [(l.shape i).2,(r.shape j).2] at t
    exact ⟨s.unique p.horizontal.1,t.unique p.horizontal.2⟩
  sizes := by
    rintro _ _ _ ⟨i,j,f⟩
    rw [List.length_append,List.length_append,(l.sizes i).1,(l.sizes i).2,
      (r.sizes j).1,(r.sizes j).2,D.add p.horizontal.1,D.add p.horizontal.2]
    exact ⟨rfl,rfl⟩

end Wiring

end
end WeakUnits.Cells.Plane
