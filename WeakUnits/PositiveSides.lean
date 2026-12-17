module
public import WeakUnits.PreserveTwo

@[expose] public section

/-! # Positivity on both sides of two- and three-generators -/
namespace WeakUnits.Rewriting
open Interval Theta
variable {P : Rules} {Z : Three P}

theorem Cell.blank_target {x : Cell P} (h : x.dst = []) : x = id [] := by
  obtain ⟨⟨u,v,l,r⟩,rfl⟩ := x.rep
  change v = [] at h
  have k : ∀ {a b : Word P} {s}, Run a s b → b = [] → s = [] ∧ a = [] := by
    intro a b s d
    induction d with
    | nil => exact fun t => ⟨rfl,t⟩
    | @cons _ _ a _ _ _ ih => exact fun t => (a.dst_ne (ih t).2).elim
  obtain ⟨rfl,rfl⟩ := k r h
  subst v
  rfl

theorem Cell3.stationary_target {x : Cell3 Z} (h : x.dst.count = 0) : x = id x.src := by
  apply (zero_iff x).mp
  obtain ⟨⟨u,v,l,r⟩,rfl⟩ := x.rep
  change v.count = 0 at h
  have k : ∀ {a b} {s}, Run3 (Z := Z) a s b → b.count = 0 → s = [] ∧ a.count = 0 := by
    intro a b s d
    induction d with
    | nil => exact fun t => ⟨rfl,t⟩
    | @cons _ _ a _ _ _ ih => exact fun t => (a.positive_side true (ih t).2).elim
  obtain ⟨rfl,_⟩ := k r h
  rfl

theorem planePersists (P : Rules) : Persists (free P).vertical (free P).row := by
  rintro a b _ ⟨k,rfl⟩ g e
  change b = Cell.id [] at e
  have u : Cell.dst a = [] := k.trans (congrArg Cell.src e)
  apply g
  change Cell.seq a b = Cell.id []
  rw [e,Cell.blank_target u]; exact Cell.left _

theorem spacePersists (Z : Three P) :
    Persists (strict Z).high.vertical (strict Z).high.row := by
  rintro a b c h g e
  have u : (Cell3.src a).dst = [] := h.1.trans (congrArg (fun t => (Cell3.src t).src) e)
  have v : (Cell3.src c).src = [] := h.src.trans (congrArg Cell.src (Cell.blank_target u))
  exact g (Cell3.blank v)

noncomputable def topLength (Z : Three P) : Length (strict Z).direct where
  rank := Cell3.count
  zero := Cell3.zero_iff
  add h := (congrArg Cell3.count h.2.symm).trans (Cell3.count_seq h.1)

theorem columnPersists (Z : Three P) : Persists (strict Z).direct (strict Z).high.vertical := by
  intro a b c h g e
  have t : (Cell3.dst a).count = 0 := (congrArg Cell.count h.1).trans
    (((spaceLength Z).zero _).mpr e)
  have k : (Cell3.src a).count = 0 :=
    (congrArg (fun u => Cell.count (Cell3.dst u)) (Cell3.stationary_target t)).symm.trans t
  exact g (((spaceLength Z).zero _).mp ((congrArg Cell.count h.src).trans k))

end WeakUnits.Rewriting
