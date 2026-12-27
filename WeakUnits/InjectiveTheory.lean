module
public import WeakUnits.TopGenerators

@[expose] public section

/-! # Small families presenting injectively fibrant full subcategories -/

namespace WeakUnits.Theta.Positive
open Site SmallObject Entire
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {M N : Pre C → Prop} {X Y Z T : Pre C}

/-- A single family gives ordinary existence tests and also a
contractible space of extensions for each map into a model. -/
structure Theory (M : Pre C → Prop) where
  Key : Type
  test : Key → Test C
  fibrant : ∀ {T}, M T → InjectiveFibrant T
  valid : ∀ {T}, M T → ∀ i, TrivialFibration ((test i).inc.into T)
  criterion : ∀ {T}, InjectiveFibrant T → (∀ i, Extends (test i).inc T) → M T

namespace Theory
variable (P : Theory M)

def change (e : ∀ T, M T ↔ N T) : Theory N where
  Key := P.Key
  test := P.test
  fibrant k := P.fibrant ((e _).mpr k)
  valid k := P.valid ((e _).mpr k)
  criterion k l := (e _).mp (P.criterion k l)

def basic (C : Cat) : Theory (C := C) InjectiveFibrant where
  Key := Empty
  test := Empty.elim
  fibrant k := k
  valid _ i := Empty.elim i
  criterion k _ := k

def complete (n : Nat) : Theory (Rect.Multi.all n).contains where
  Key := Realization.Completion.Keys n
  test := Realization.Completion.tests n
  fibrant k := k.fibrant.injective
  valid k := Realization.Completion.valid k
  criterion k := Realization.Completion.criterion k

def truncated (n : Nat) : Theory (Rect.Multi.truncated n).contains where
  Key := Models.Index n
  test := Models.tests n
  fibrant k := k.1.fibrant.injective
  valid k := Models.valid k
  criterion k := Models.criterion k

theorem extends_of_trivial {a : Transform X Y} (h : TrivialFibration (a.into T)) :
    Extends a T := by
  intro f
  obtain ⟨s⟩ := TrivialFibration.contracts h
  exact ⟨Transform.forget (s.sectionMap.app f.plain),congrArg Transform.forget (s.right f.plain)⟩

theorem extensions (T : Pre C) :
    M T ↔ InjectiveFibrant T ∧ ∀ i, Extends (P.test i).inc T :=
  ⟨fun k => ⟨P.fibrant k,fun i => extends_of_trivial (P.valid k i)⟩,
    fun h => P.criterion h.1 h.2⟩

theorem enriched (T : Pre C) :
    M T ↔ InjectiveFibrant T ∧ ∀ i, TrivialFibration ((P.test i).inc.into T) :=
  ⟨fun k => ⟨P.fibrant k,P.valid k⟩,
    fun h => P.criterion h.1 fun i => extends_of_trivial (h.2 i)⟩

end Theory

end
end WeakUnits.Theta.Positive
