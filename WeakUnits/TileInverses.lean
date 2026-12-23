module
public import WeakUnits.TileLiftAfter

@[expose] public section

/-! # Weak inverses for actions of positive powers -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}


/-- The unit predicate is invariant under isomorphisms and is represented
by idempotents up to isomorphism. -/
structure Marked (D : Domain G) : Prop where
  change : ∀ {p q f}, f ∶ p ⟹ q → D.marked p → D.marked q
  mul : ∀ {p}, D.marked p → ∃ m, UnitData p m

structure Inverse (D : Domain G) (a b : G.Cell) : Prop where
  fwd : Face a
  bwd : Face b
  src : G.src b = G.tgt a
  tgt : G.tgt b = G.src a
  unit : D.marked (a ◇ b)
  counit : D.marked (b ◇ a)

def Equiv (D : Domain G) (a : G.Cell) : Prop := ∃ b, Inverse D a b

namespace Inverse

theorem symm (r : Inverse D a b) : Inverse D b a :=
  ⟨r.bwd,r.fwd,r.tgt.symm,r.src.symm,r.counit,r.unit⟩

theorem tensor (v : Inverse D a b) (w : Inverse D c f) :
    Inverse D (a ⊠ c) (b ⊠ f) := by
  refine ⟨v.fwd.h w.fwd,v.bwd.h w.bwd,?_,?_,?_,?_⟩
  · rw [sh,th,v.src,w.src]
  · rw [sh,th,v.tgt,w.tgt]
  · rw [← interchange v.src.symm w.src.symm]
    exact D.tensor v.unit w.unit
  rw [← interchange v.tgt w.tgt]
  exact D.tensor v.counit w.counit

theorem sandwich (h : Marked D) (v : Inverse D a b) (w : Inverse D c f)
    (i : G.tgt a = G.src c) : D.marked ((a ◇ c) ◇ f ◇ b) := by
  obtain ⟨m,z⟩ := h.mul w.unit
  have t := z.lam v.bwd (v.src.trans (i.trans (sv _ _).symm))
  have y := v.fwd.link.v t
  rw [va c f b] at y
  rw [va]
  exact h.change y.symm v.unit

theorem seq (h : Marked D) (v : Inverse D a b) (w : Inverse D c f)
    (i : G.tgt a = G.src c) : Inverse D (a ◇ c) (f ◇ b) :=
  ⟨v.fwd.v w.fwd,w.bwd.v v.bwd,by rw [sv,tv,w.src],by rw [tv,sv,v.tgt],
    sandwich h v w i,sandwich h w.symm v.symm (w.tgt.trans (i.symm.trans v.src.symm))⟩
end Inverse

namespace Equiv

theorem of_mark (h : Marked D) (v : D.marked a) : Equiv D a := by
  obtain ⟨m,k⟩ := h.mul v
  have x := h.change k.reduce.symm v
  exact ⟨a,k.face,k.face,k.loop.symm,k.loop,x,x⟩

theorem tensor (p : Equiv D a) (q : Equiv D b) : Equiv D (a ⊠ b) := by
  obtain ⟨_,x⟩ := p
  obtain ⟨_,y⟩ := q
  exact ⟨_,x.tensor y⟩

theorem seq (p : Equiv D a) (q : Equiv D b) (h : Marked D) (i : G.tgt a = G.src b) :
    Equiv D (a ◇ b) := by
  obtain ⟨_,x⟩ := p
  obtain ⟨_,y⟩ := q
  exact ⟨_,x.seq h y i⟩
end Equiv

end
end WeakUnits.Tiles
