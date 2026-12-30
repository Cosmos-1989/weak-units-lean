module
public import WeakUnits.SquareFactorClasses

@[expose] public section

/-! # Square-exchange classes form a model of history factorization -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders
variable {P : Rules} {Z : Three P}
variable {l k : Steps3 Z} {p q : List (Steps3 Z → Prop)} {K : List Nat}

theorem square_rule : ExchangePair (Z := Z) = Swap :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => propext swap_iff

theorem orbit_iff : orbit l k ↔ Exchange3 l k := by
  unfold orbit
  rw [square_rule]
  exact ⟨forget_locks, Exchange3.locked⟩

theorem orbit_eq : orbit l = orbit k ↔ Exchange3 l k := by
  constructor
  · intro e
    exact orbit_iff.mp (show orbit l k from e.symm ▸ (show orbit k k from .refl _))
  intro h
  funext t
  exact propext (orbit_iff.trans (Iff.trans
    (Iff.intro (fun u => h.symm.trans u) (fun u => h.trans u)) orbit_iff.symm))

def orbitModel (Z : Three P) : Model (Action Z) (Steps3 Z → Prop) where
  presents a l := a = orbit l
  rule := Swap
  unique _ h k := h.trans k.symm
  split _ := ⟨_,_,rfl,rfl⟩
  changes h f := h.trans (orbit_eq.mpr (.one (Adjacent.shift_three f)))
  same h f := (orbit_eq.mp (h.symm.trans f)).locked

theorem split_iff : SplitAt l K p ↔ Blocks (orbitModel Z) l K p := by
  constructor
  · intro t
    induction t with
    | one h => exact .one h rfl
    | more h _ ih => exact .more h rfl ih
  intro t
  induction t with
  | one h e => cases e; exact .one h
  | more h e _ ih => cases e; exact .more h ih

theorem decomposes_iff :
    decomposes l p ↔ Factors (orbitModel Z) (orbit l) p :=
  ⟨fun ⟨k,t,h,d⟩ => ⟨k,t,orbit_eq.mpr (orbit_iff.mp h),split_iff.mp d⟩,
    fun ⟨k,t,h,d⟩ => ⟨k,t,orbit_iff.mpr (orbit_eq.mp h),split_iff.mpr d⟩⟩

theorem refines_iff :
    refines l p q ↔ Finer (orbitModel Z) (orbit l) p q :=
  ⟨fun ⟨k,t,u,h,d,b,s⟩ =>
    ⟨k,t,u,orbit_eq.mpr (orbit_iff.mp h),split_iff.mp d,split_iff.mp b,s⟩,
    fun ⟨k,t,u,h,d,b,s⟩ =>
    ⟨k,t,u,orbit_iff.mpr (orbit_eq.mp h),split_iff.mpr d,split_iff.mpr b,s⟩⟩

end WeakUnits.Rewriting.Syntax
