module
public import WeakUnits.LocalUnitPreimages

@[expose] public section

/-! # Preservation up to a realized unit class -/
namespace WeakUnits.Cells
universe u
namespace Step
open StrictMap
variable {B C : Type u} {d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Layer S} {X' : Layer T}
    {Y : Layer X.next} {Y' : Layer X'.next} {i : Fin w} {h : i.val = d}
    {R : Parallel Y} {R' : Parallel Y'}
    {p : Step f X X'} {q : Step p.next Y Y'}
noncomputable section
/-- The target unit is allowed to depend on the source unit. -/
def Carries (p : Step f X X') (q : Step p.next Y Y')
    (a : ∀ z (x : X.X z), Hom Y x x → Prop)
    (b : ∀ z (x : X'.X z), Hom Y' x x → Prop) (E : Parallel Y') : Prop :=
  ∀ z (x : X.X z) (s : Hom Y x x), a z x s →
    ∃ t : Hom Y' (p.val z x) (p.val z x), b _ _ t ∧ E _ (p.onHom q s) t

theorem carries_iff (J : Input Y' i h R')
    {a : ∀ z (x : X.X z), Hom Y x x → Prop}
    {b : ∀ z (x : X'.X z), Hom Y' x x → Prop} {E : Parallel Y'} (l : E = R')
    (j : ∀ z (x : X.X z) (s : Hom Y x x), a z x s ↔ Acts Y i h R s)
    (k : ∀ z (x : X'.X z) (t : Hom Y' x x), b z x t ↔ Acts Y' i h R' t) :
    Carries p q a b E ↔ Keeps p q i h R R' := by
  subst E
  constructor
  · intro u z x s m
    obtain ⟨t,v,e⟩ := u z x s ((j z x s).mpr m)
    exact acts_of_related J e ((k _ _ _).mp v)
  · intro u z x s m
    exact ⟨p.onHom q s,(k _ _ _).mpr (u z x s ((j z x s).mp m)),(J.congr.eqv _).refl _⟩

end
end Step
end WeakUnits.Cells
