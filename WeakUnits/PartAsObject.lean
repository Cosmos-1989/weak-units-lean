module
public import WeakUnits.SiteIso

@[expose] public section

/-! # Subpresheaves as objects and pointwise bijections -/
namespace WeakUnits.Theta.Site
variable {C : Cat} {X Y : SetPre C}

def Part.asPre (A : Part X) : SetPre C where
  obj x := { s : X.obj x // A.has s }
  res f s := ⟨_,A.stable f s.property⟩
  ident s := Subtype.ext (X.ident s.val)
  comp f g s := Subtype.ext (X.comp f g s.val)

def Part.embed (A : Part X) : NatMap A.asPre X := ⟨Subtype.val,fun _ _ => rfl⟩

def discrete (C : Cat) (E : Type) : SetPre C :=
  ⟨fun _ => E,fun _ => id,fun _ => rfl,fun _ _ _ => rfl⟩

namespace NatMap
variable (p : NatMap X Y) (one : ∀ x, Function.Injective (@p.app x))
    (all : ∀ x, ∀ t : Y.obj x, ∃ s, p.app s = t)

noncomputable def iso : SetIso X Y where
  to := p
  inv := ⟨fun {x} t => (all x t).choose,by
    intro x y f s
    apply one x
    rw [(all _ _).choose_spec,p.natural,(all _ _).choose_spec]⟩
  left := fun {_} s => one _ (all _ (p.app s)).choose_spec
  right := fun {_} t => (all _ t).choose_spec

end NatMap
end WeakUnits.Theta.Site
