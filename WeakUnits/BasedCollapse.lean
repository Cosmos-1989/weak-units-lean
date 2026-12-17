module
public import WeakUnits.IncidenceNerve

@[expose] public section

/-! # Forgetting vertices reflects collapses and active refinements -/
namespace WeakUnits.Interval.Enriched.Boundary
open Rewriting Theta Pasting Collapse
variable {S : Cat} {A : Enriched S} {E : Type} {G : Incidence E}
   {L : A.Boundary G} {X Y : Shape S} {D : Support S}

/-- A monotone self-map of a finite nonempty ordinal has a fixed vertex. -/
theorem fixed {n} (f : Arrow n n) : ∃ i, ∃ hi : i ≤ n, f.atV i hi = i := by
  apply Classical.byContradiction
  intro k
  have lt (i hi) : i < f.atV i hi := by
    induction i with
    | zero => exact Nat.pos_of_ne_zero (fun h => k ⟨_,_,h⟩)
    | succ i ih =>
      have a := ih (Nat.le_of_succ_le hi)
      have b := f.mono i (i+1) (Nat.le_of_succ_le hi) hi (Nat.le_succ _)
      exact Nat.lt_of_le_of_ne (Nat.le_trans a b) (fun e => k ⟨_,_,e.symm⟩)
  exact Nat.not_lt_of_ge (f.bound n (Nat.le_refl _)) (lt _ _)

namespace Based
variable (H : Collapse S D) {p : L.Based X} {q : L.Based Y}

def src (p : L.Based X) := p.vertex 0 (Nat.zero_le _)
def dst (p : L.Based X) := p.vertex X.len (Nat.le_refl _)

theorem vertex_eq (p : L.Based X) {i j a b} (e : i = j) : p.vertex i a = p.vertex j b := by
  subst j; rfl

theorem src_active {f : Hom X Y} (h : Support.Ordinal.Active f.outer) :
    (q.res f).src = q.src := vertex_eq q h.1

theorem dst_active {f : Hom X Y} (h : Support.Ordinal.Active f.outer) :
    (q.res f).dst = q.dst := vertex_eq q h.2

theorem active_eq {f : Hom X Y} (h : Support.Ordinal.Active f.outer) (s : q.src = p.src) :
    q.res f = p ↔ q.data.res f = p.data :=
  ⟨fun e => congrArg data e,fun e => same e 0 (Nat.zero_le _) ((src_active h).trans s)⟩

include H
theorem nondegenerate :
    Nondegenerate (Support.wreathSystem D) L.nerve p ↔
    Nondegenerate (Support.wreathSystem D) A.nerve p.data := by
  have c := wreathClosed H
  constructor
  · intro h
    apply detected c
    intro f e
    obtain ⟨i,hi,u⟩ := fixed (Hom.outer f)
    apply c.stabilizer h
    exact same (p := p.res f) (q := p) e i hi (p.vertex_eq u)
  intro h
  apply detected c
  intro f e
  exact c.stabilizer h (f := f) (congrArg data e)

theorem preserves (u : ∀ {X : Shape S} {a : A.Panel X},
    Nondegenerate (Support.wreathSystem D) A.nerve a →
    Preserves (X := A.nerve) (Support.wreathSystem D) (z := X) a)
    (h : Nondegenerate (Support.wreathSystem D) L.nerve p) :
    Preserves (X := L.nerve) (Support.wreathSystem D) (z := X) p := by
  intro Y f k
  apply (nondegenerate H (p := p.res f)).mpr
  exact u ((nondegenerate H).mp h) f k

end Based
end WeakUnits.Interval.Enriched.Boundary
