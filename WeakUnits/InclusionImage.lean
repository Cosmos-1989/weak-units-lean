module
public import WeakUnits.PartialParameter
public import WeakUnits.SimplicialIso

@[expose] public section

/-! # Identification of a simplicial monomorphism with its image -/

namespace WeakUnits.Pasting
noncomputable section
variable {X Y : Simp} {f : Map X Y}

def Map.factor (f : Map X Y) : Map X f.range.toSimp :=
  ⟨fun x => ⟨f.app x,⟨x,rfl⟩⟩,fun u t => Subtype.ext (f.natural u t)⟩

def Map.rangeEquiv (h : ∀ m, Function.Injective (f.app (m := m))) :
    SimpIso X f.range.toSimp where
  to := f.factor
  inv := {
    app := fun t => Classical.choose t.property
    natural := fun {m _} u t => h m ((Classical.choose_spec
      ((f.range.toSimp.act u t).property)).trans
        ((congrArg (Y.act u) (Classical.choose_spec t.property)).symm.trans
          (f.natural u _).symm))
  }
  left {m} t := h m (Classical.choose_spec (f.factor.app t).property)
  right t := Subtype.ext (Classical.choose_spec t.property)

theorem Map.range_factor (h : ∀ m, Function.Injective (f.app (m := m))) :
    (f.rangeEquiv h).to.thenMap f.range.incl = f := rfl

end
end WeakUnits.Pasting
