module
public import WeakUnits.SupportFiltration

@[expose] public section

/-! # Lower-dimensional supports and the skeleton of a representable -/
namespace WeakUnits.Theta
open Site
variable {C : Cat} {S : Support C} {x y z : C.Obj}

/-- A bound on the dimension of a shape. -/
structure Height (S : Support C) where
  low : C.Obj → Prop
  active : ∀ {x y} {a : C.hom x y}, S.active a → low x → low y
  inert : ∀ {x y} {b : C.hom x y}, S.inert b → low y → low x

namespace Height
variable (d : Height S)

noncomputable def sk (z : C.Obj) : Part (yo (C := C) z) where
  has f := d.low (S.image f)
  stable f g h := by
    obtain ⟨_,e,_⟩ := S.pre f g
    exact d.inert e h

theorem supported (z) : S.Supported (d.sk z) := by
  intro x f h
  change d.low (S.image (S.embed f))
  rw [(S.embed_eq (S.spec f).2.1).1]
  exact h

theorem all (h : d.low z) : d.sk z = full (yo z) :=
  Part.ext fun f => iff_of_true (d.inert (S.spec f).2.1 h) trivial

theorem source (f : C.hom x z) (h : d.low x) : (d.sk z).has f :=
  d.active (S.spec f).1 h

theorem target (f : C.hom x y) (g : C.hom y z) (u : (d.sk y).has f) :
    (d.sk z).has (C.mul f g) := by
  rw [← (S.spec f).2.2,C.assoc]
  exact (d.sk z).stable _ (d.source (C.mul (S.embed f) g) u)

theorem iff_factor (f : C.hom x z) :
    (d.sk z).has f ↔ ∃ y, d.low y ∧ ∃ (a : C.hom x y) (b : C.hom y z), C.mul a b = f := by
  refine ⟨fun u => ⟨_,u,S.principal f,S.embed f,(S.spec f).2.2⟩,?_⟩
  rintro ⟨_,h,a,b,rfl⟩
  exact (d.sk _).stable a (d.source b h)

theorem restricted (z) : S.Region ((S.core z).inter (d.sk z)) (d.sk z) :=
  ⟨Support.Supported.inter (S.core_supported z) (d.supported z),d.supported z,
    Part.snd _ _,fun _ t => t⟩

theorem enlarged (z) : S.Region ((S.core z).union (d.sk z)) (full _) :=
  ⟨Support.Supported.union (S.core_supported z) (d.supported z),S.full_supported z,
    top _,fun _ h => .inl h.1⟩

theorem sk_exact {T : Pre C} (fib : Cylinders T) (segal : S.Segal T) (z) :
    Exact T ((S.core z).inter (d.sk z)) (d.sk z) :=
  (d.restricted z).from_segal fib segal

theorem enlarged_exact {T : Pre C} (fib : Cylinders T) (segal : S.Segal T) (z) :
    Exact T ((S.core z).union (d.sk z)) (full _) :=
  (d.enlarged z).from_segal fib segal

end Height
end WeakUnits.Theta
