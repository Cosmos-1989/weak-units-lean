module
public import WeakUnits.ColourTransport

@[expose] public section

/-! # Determinism and existence of colour propagation through an arbitrary word -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {C : Type} {G K L : U.Ends → Type} {D : Widths U}
    {x y z t u v : Tile G} {a b c r s : Tile K} {i₀ i₁ o₀ o₁ h k : List C}

namespace Wiring

namespace Gate
open Expression
variable (F : Gate D C G K) {w : U.Ends}

structure Functional (F : Gate D C G K) : Prop where
  exists_gate : ∀ {w} (g : G w) {i : List C}, i.length = D.len (Tile.symbol g).src →
    ∃ o k, F.gate g i o k
  unique : ∀ {w} {g : G w} {i o p a b}, F.gate g i o a → F.gate g i p b → o = p ∧ a = b

variable {F}
namespace Functional
variable (fn : F.Functional)
include fn

theorem total (x : Tile G) (p : i₀.length = D.len x.src) : ∃ o a, F.run x i₀ o a := by
  revert i₀
  refine Tile.induction (F := fun x => ∀ {i : List C}, i.length = D.len x.src →
    ∃ o a, F.run x i o a) ?_ ?_ ?_ x
  · intro w g i p
    obtain ⟨o,k,h⟩ := fn.exists_gate g p
    exact ⟨o,Tile.symbol k,k,h,rfl⟩
  · intro x y z h l q i p
    rw [D.add h.horizontal.1] at p
    obtain ⟨a,u,t⟩ := l (i := i.take (D.len x.src)) (by rw [List.length_take]; omega)
    obtain ⟨b,v,s⟩ := q (i := i.drop (D.len x.src)) (by rw [List.length_drop]; omega)
    obtain ⟨m,g⟩ := Product.across (x := u) (y := v) (by
      rw [((F.rigid x).shape t).1,((F.rigid y).shape s).1]
      exact h.horizontal.1.line.2.1)
    have j := F.across h g t s
    rw [List.take_append_drop] at j
    exact ⟨_,_,j⟩
  intro x y z h l q i p
  rw [h.vertical.1] at p
  obtain ⟨a,u,t⟩ := l p
  obtain ⟨b,v,s⟩ := q (((F.rigid x).sizes t).2.trans (congrArg D.len h.vertical.2.1))
  obtain ⟨m,g⟩ := Product.down (x := u) (y := v) (by
    rw [((F.rigid x).shape t).2,((F.rigid y).shape s).1]
    exact h.vertical.2.1)
  exact ⟨_,_,F.down h g t s⟩

theorem deterministic (h : F.run x i₀ o₀ a) (v : F.run x i₁ o₁ b) (e : i₀ = i₁) :
    o₀ = o₁ ∧ a = b := by
  revert i₀ i₁ o₀ o₁ a b
  refine Tile.induction (F := fun x => ∀ {l r p q a b}, F.run x l p a → F.run x r q b →
    l = r → p = q ∧ a = b) ?_ ?_ ?_ x
  · rintro w g i _ u v a b h l rfl
    obtain ⟨c,m,rfl⟩ := h
    obtain ⟨d,n,rfl⟩ := l
    obtain ⟨rfl,rfl⟩ := fn.unique m n
    exact ⟨rfl,rfl⟩
  · intro x y z h l q _ _ _ _ _ _ a b e
    rw [F.tensor h] at a b
    obtain ⟨u,v,i⟩ := a
    obtain ⟨s,t,j⟩ := b
    obtain ⟨p,k⟩ := List.append_inj e (((F.rigid x).sizes u).1.trans ((F.rigid x).sizes s).1.symm)
    obtain ⟨rfl,rfl⟩ := l u s p
    obtain ⟨rfl,rfl⟩ := q v t k
    exact ⟨rfl,i.unique j⟩
  intro x y z h l q _ _ _ _ _ _ a b e
  rw [F.stack h] at a b
  obtain ⟨u,v,i⟩ := a
  obtain ⟨s,t,j⟩ := b
  obtain ⟨d,rfl⟩ := l u s e
  obtain ⟨rfl,rfl⟩ := q v t d
  exact ⟨rfl,i.unique j⟩

end Functional

end Gate

end Wiring

end
end WeakUnits.Cells.Plane
