module
public import WeakUnits.DefinitionSeven
public import WeakUnits.FiniteRealization

@[expose] public section

/-! # The objects, arrows and weak equivalences of the relative source of realization -/

namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Positive
open Tower (Strict)
open Tower.Tensor
noncomputable section
variable {n : Nat} {U V : Globular n}

theorem objects (U : Globular n) : (∃ X : Model n, X.val = U) ↔ Functorial U := by
  refine Iff.trans ?_ (functorial_iff U).symm
  exact ⟨fun ⟨X,e⟩ => e ▸ X.property,fun r => ⟨⟨U,r⟩,rfl⟩⟩

variable {X Y : Model n} {u : Strict (FaceMap.ident (initial n)) X.val Y.val}
theorem functorial (X : Model n) : Functorial X.val :=
  (functorial_iff _).mpr X.property

theorem arrows :
    (∃ p : Arrow X Y, p.read = u) ↔ Tower.Tensor.Preserves u := by
  refine Iff.trans ?_ (morphism (functorial X) (functorial Y) u).symm
  exact ⟨fun ⟨p,e⟩ => e ▸ p.marked,
    fun v => ⟨Arrow.pack v,Arrow.read_pack v⟩⟩

theorem weak_arrows :
    (∃ p : Arrow X Y, p.read = u ∧ (source n).weak p) ↔ Tower.Tensor.Preserves u ∧ u.DK := by
  constructor
  · rintro ⟨p,e,v⟩
    exact ⟨arrows.mp ⟨p,e⟩,e ▸ (show p.read.DK from v)⟩
  rintro ⟨a,b⟩
  obtain ⟨p,rfl⟩ := (arrows (X := X) (Y := Y) (u := u)).mpr a
  exact ⟨p,rfl,b⟩

theorem realization_criterion (e : Tower.Tensor.Preserves u) :
    ∃ p : Arrow X Y, p.read = u ∧
      p.send = Strict.Marked.action ((morphism (functorial X) (functorial Y) _).mp e) .unit ∧
      (Realization.Pointwise p.send ↔ u.DK) ∧
      ∀ f : Arrow X Y, f.read = u → f = p := by
  obtain ⟨p,rfl⟩ := (arrows (X := X) (Y := Y) (u := u)).mpr e
  exact ⟨p,rfl,rfl,p.criterion,fun _ z => Arrow.ext z⟩

end
end WeakUnits.Cells.Native.Globular
