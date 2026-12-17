module
public import WeakUnits.ProperParts
public import WeakUnits.ThetaTop
public import WeakUnits.ThetaCollapseCells
public import WeakUnits.CoreReduction

@[expose] public section

/-! # The two codimension-one faces of a globe

In a representable globe every nonactive section comes from a face.
Both copies are embedded. Their intersection consists precisely of the
common nonactive sections of the next smaller globe.
-/
namespace WeakUnits.Theta
open Pasting Collapse.Wreath

structure GlobeFaces {C : Cat} (S : Support C) (z w : C.Obj) where
  face : Bool → C.hom z w
  embedded : ∀ e, S.inert (face e)
  misses : ∀ e, ¬ S.active (face e)
  cover : ∀ {x} (f : C.hom x w), ¬ S.active f → ∃ e, ∃ g, C.mul g (face e) = f
  meet : ∀ {x} (f g : C.hom x z),
    C.mul f (face false) = C.mul g (face true) ↔ f = g ∧ ¬ S.active f

namespace GlobeFaces
variable {C : Cat} {S : Support C} {z w : C.Obj} {X : Shape C}

theorem on_edge {m} {f : Arrow m 1} {i j} (a : Cross f i j) :
    Support.Ordinal.Active f := by
  have l : f.first ≤ j.val := Nat.le_trans (f.mono _ _ _ _ (Nat.zero_le i.val)) a.1
  have r : j.val < f.last := Nat.lt_of_lt_of_le a.2
    (f.mono _ _ _ _ i.isLt)
  have u := f.last_le
  constructor <;> omega

def suspend (a : C.hom z w) : Hom (susp z) (susp w) :=
  ⟨Arrow.ident 1,fun _ _ _ => a⟩

theorem at_edge (f : Hom X (susp z)) (a : C.hom z w) (i j) (h : Cross f.outer i j) :
    (mul f (suspend a)).inner i j h = C.mul (f.inner i j h) a :=
  component f (suspend a) i j j h (self j) h

variable (d : GlobeFaces S z w)

theorem side_exists (f : Hom X (susp w)) (k : ¬ Support.Wreath.Active S f) :
    ∃ e, ∀ i j h, ∃ b, C.mul b (d.face e) = f.inner i j h := by
  by_cases a : Support.Ordinal.Active f.outer
  · obtain ⟨i,h⟩ := Support.Ordinal.onto a (0 : Fin 1)
    have u : ¬ S.active (f.inner i (0 : Fin 1) h) := by
      intro v
      apply k
      refine ⟨a,?_⟩
      intro t j l
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl := same_slot l h
      exact v
    obtain ⟨e,g,b⟩ := d.cover _ u
    refine ⟨e,?_⟩
    intro t j l
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl := same_slot l h
    exact ⟨g,b⟩
  exact ⟨false,fun _ _ h => (a (on_edge h)).elim⟩

theorem cover_susp (f : Hom X (susp w)) (k : ¬ Support.Wreath.Active S f) :
    ∃ e, ∃ g : Hom X (susp z), mul g (suspend (d.face e)) = f := by
  obtain ⟨e,r⟩ := d.side_exists f k
  let g : Hom X (susp z) := ⟨f.outer,fun i j h => (r i j h).choose⟩
  exact ⟨e,g,Hom.ext rfl fun i j _ h => (at_edge g _ i j h).trans (r i j h).choose_spec⟩

theorem meet_susp (f g : Hom X (susp z)) :
    mul f (suspend (d.face false)) = mul g (suspend (d.face true)) ↔
    f = g ∧ ¬ Support.Wreath.Active S f := by
  constructor
  · intro e
    have t : f.outer = g.outer := congrArg (fun p : Hom X (susp w) => p.outer) e
    have pair (i j) (u : Cross f.outer i j) (v : Cross g.outer i j) :=
      (d.meet (f.inner i j u) (g.inner i j v)).mp
        ((at_edge f _ i j u).symm.trans
          ((Support.Wreath.inner_eq e i j u v).trans (at_edge g _ i j v)))
    refine ⟨Hom.ext t fun i j u v => (pair i j u v).1,?_⟩
    intro h
    obtain ⟨i,k⟩ := Support.Ordinal.onto h.1 (0 : Fin 1)
    exact (pair i (0 : Fin 1) k (t ▸ k)).2 (h.2 i (0 : Fin 1) k)
  rintro ⟨rfl,h⟩
  refine Hom.ext rfl ?_
  intro i j u v
  have b : ¬ S.active (f.inner i j u) := by
    intro a
    apply h
    refine ⟨on_edge u,?_⟩
    intro l k y
    obtain rfl : k = j := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl := same_slot y u
    exact a
  exact (at_edge f _ i j u).trans (((d.meet _ _).mpr ⟨rfl,b⟩).trans (at_edge f _ i j v).symm)

noncomputable def next : GlobeFaces (Support.wreathSystem S) (susp z) (susp w) where
  face e := suspend (d.face e)
  embedded e := ⟨Support.Ordinal.inert_id 1,fun _ _ _ => d.embedded e⟩
  misses e h := d.misses e (h.2 (0 : Fin 1) (0 : Fin 1) (self (0 : Fin 1)))
  cover := d.cover_susp
  meet := d.meet_susp

end GlobeFaces
end WeakUnits.Theta
