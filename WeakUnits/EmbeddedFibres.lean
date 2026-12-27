module
public import WeakUnits.ActiveEmbedding

@[expose] public section

/-! # An active embedding preserves and reflects the complete labelled fibre -/

namespace WeakUnits.Theta
open Site Collapse CutMaps Dimension
noncomputable section
variable {n : Nat} {A B C : SetPre (theta n)} {m : NatMap A B} {k : NatMap B C}

namespace ActiveEmbedding
variable (e : ActiveEmbedding m) {r : A.obj (topGlobe n).obj}

def send (p : Fibre A r) : Fibre B (m.app r) where
  shape := p.shape
  label := m.app p.label
  nd := (e.nd _).mp p.nd
  over := (m.natural _ p.label).symm.trans (congrArg m.app p.over)

theorem operators (p q : Fibre A r) (f : (theta n).hom p.shape q.shape) :
    A.res f q.label = p.label ↔ B.res f (e.send q).label = (e.send p).label :=
  ⟨fun h => (m.natural _ _).symm.trans (congrArg m.app h),
    fun h => e.inject ((m.natural _ _).trans h)⟩

theorem reflects (p q : Fibre A r) : p.Refines q ↔ (e.send p).Refines (e.send q) :=
  ⟨fun ⟨f,u,h⟩ => ⟨f,u,(e.operators p q f).mp h⟩,
   fun ⟨f,u,h⟩ => ⟨f,u,(e.operators p q f).mpr h⟩⟩

theorem inj : Function.Injective (e.send (r := r)) := by
  rintro ⟨x,a,u,h⟩ ⟨y,b,v,k⟩ t
  obtain rfl : x = y := congrArg Fibre.shape t
  have w := Fibre.label_heq t
  exact Fibre.ext (congrArg (Sigma.mk x) (e.inject (eq_of_heq w)))

theorem onto (q : Fibre B (m.app r)) : ∃ p : Fibre A r, e.send p = q := by
  rcases q with ⟨x,b,u,h⟩
  obtain ⟨a,rfl⟩ := e.extend _ ((topGlobe n).active x) b ⟨r,h.symm⟩
  exact ⟨⟨x,a,(e.nd a).mpr u,e.inject ((m.natural _ _).trans h)⟩,rfl⟩

def change (e : ActiveEmbedding m) (r : A.obj (topGlobe n).obj) :
    FibreChange (N := A) (M := B) r (m.app r) where
  all := ⟨e.send,e.reflects,e.inj,e.onto⟩
  restrict _ := Iff.rfl
  rigid := by
    intro h p q
    obtain ⟨a,rfl⟩ := e.onto p
    obtain ⟨b,rfl⟩ := e.onto q
    exact fun f g u v t w => h a b f g u v ((e.operators a b f).mpr t)
      ((e.operators a b g).mpr w)

end ActiveEmbedding

end
end WeakUnits.Theta
