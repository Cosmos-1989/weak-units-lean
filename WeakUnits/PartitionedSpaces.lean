module
public import WeakUnits.FibreTruncation
public import WeakUnits.SimplicialIso
public import WeakUnits.RimComponents

@[expose] public section

/-! # Discrete indices of a family decomposing a simplicial space -/
namespace WeakUnits.Pasting
noncomputable section
variable {I B : Type} {E : I → Simp} {Y : B → Simp} {f : I → B}
    {g : ∀ i, Map (E i) (Y (f i))}

def taggedAt (f : I → B) (g : ∀ i, Map (E i) (Y (f i))) {m : Nat} (i : I)
    (x : (E i).obj m) : Σ b, (Y b).obj m := ⟨f i,(g i).app x⟩

structure Partition (f : I → B) (g : ∀ i, Map (E i) (Y (f i))) : Prop where
  cover : ∀ {m b} (y : (Y b).obj m), ∃ i, ∃ x : (E i).obj m, taggedAt f g i x = ⟨b,y⟩
  index : ∀ {m i j} {x : (E i).obj m} {z : (E j).obj m},
    taggedAt f g i x = taggedAt f g j z → i = j
  mono : ∀ (i : I) (m), Function.Injective ((g i).app (m := m))

namespace Partition
variable (p : Partition f g) {m : Nat} {b : B}

def idx (p : Partition f g) (y : (Y b).obj m) : I := (p.cover y).choose

theorem unique_index (y : (Y b).obj m) {i} {x : (E i).obj m}
    (h : taggedAt f g i x = ⟨b,y⟩) : p.idx y = i := by
  obtain ⟨_,k⟩ := (p.cover y).choose_spec
  exact p.index (k.trans h.symm)

theorem applied (i : I) (x : (E i).obj m) : p.idx ((g i).app x) = i :=
  p.unique_index _ (i := i) (x := x) rfl

def label (p : Partition f g) (b : B) : Map (Y b) (discrete I) where
  app := p.idx
  natural := by
    intro n m a x
    obtain ⟨i,u,e⟩ := p.cover x
    cases e
    rw [← (g i).natural]
    exact (p.applied _ _).trans (p.applied _ _).symm

theorem hits (i : I) (y : (Y (f i)).obj m) (e : p.idx y = i) :
    ∃ x, (g i).app x = y := by
  have w : ∃ x, taggedAt f g (p.idx y) x = ⟨_,y⟩ := (p.cover y).choose_spec
  rw [e] at w
  obtain ⟨x,h⟩ := w
  exact ⟨x,eq_of_heq (Sigma.mk.inj h).2⟩

end Partition
end
end WeakUnits.Pasting
