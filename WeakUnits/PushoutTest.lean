module
public import WeakUnits.CotensorSquare

@[expose] public section

/-! # Stability of enriched lifting under pushout -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

structure Pushout (a : Transform X Y) (b : Transform X Z) (c : Transform Y T)
    (d : Transform Z T) : Prop where
  comm : a.thenMap c = b.thenMap d
  glue : ∀ {R : Pre C} (u : Transform Y R) (v : Transform Z R),
    a.thenMap u = b.thenMap v → ∃ w : Transform T R, c.thenMap w = u ∧ d.thenMap w = v
  unique : ∀ {R : Pre C} {u v : Transform T R},
    c.thenMap u = c.thenMap v → d.thenMap u = d.thenMap v → u = v

namespace Pushout
variable {a : Transform X Y} {b : Transform X Z} {c : Transform Y T} {d : Transform Z T}
    {H G : Pre C} (h : Pushout a b c d)

theorem flip (h : Pushout a b c d) : Pushout b a d c := by
  refine ⟨h.comm.symm,?_,fun l r => h.unique r l⟩
  intro R u v e
  obtain ⟨w,l,r⟩ := h.glue v u e.symm
  exact ⟨w,r,l⟩

include h in
theorem transport {p : Transform H G} (k : Lifts a p) : Lifts d p := by
  intro u v e
  have s : (b.thenMap u).thenMap p = a.thenMap (c.thenMap v) :=
    (congrArg (fun w => b.thenMap w) e).trans
      (congrArg (fun w => w.thenMap v) h.comm.symm)
  obtain ⟨w,l,r⟩ := k _ _ s
  obtain ⟨f,q,t⟩ := h.glue w u l
  exact ⟨f,t,h.unique ((congrArg (fun j => j.thenMap p) q).trans r)
    ((congrArg (fun j => j.thenMap p) t).trans e)⟩

include h in
theorem enriched (k : Pasting.TrivialFibration (a.into H)) : Pasting.TrivialFibration (d.into H) :=
  fun i => (lift_iff _ _ i).mpr (h.transport ((lift_iff a H i).mp (k i)))

end Pushout
end
end SmallObject
end WeakUnits.Theta
