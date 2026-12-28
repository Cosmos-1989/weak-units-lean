module
public import WeakUnits.StrictUnderSpace

@[expose] public section

/-! # A homotopy inverse with prescribed values on a subspace -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
universe u v w
variable {n : Nat} {A : Space.{u} n} {X : Space.{v} n} {Y : Space.{w} n}
    {i : Hom A X} {j : Hom A Y} {f : Hom X Y}

theorem Invertible.prescribed (e : Invertible f) (k : Fibrant X)
    (m : Mono j) (a : i.comp f = j) :
    ∃ r : Hom Y X, j.comp r = i ∧
      Homotopic (Hom.id X) (f.comp r) ∧ Homotopic (Hom.id Y) (r.comp f) := by
  obtain ⟨g,l,h⟩ := e
  have t : Homotopic (j.comp g) i := by
    rw [← a]
    exact l.symm.pre i
  obtain ⟨r,b,p⟩ := m.adjust k t
  exact ⟨r,b,l.trans (p.pre f),h.trans (p.post f)⟩

end
end WeakUnits.Rezk.Kan
