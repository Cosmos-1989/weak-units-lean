module
public import Geometry.OccurrenceHistories

@[expose] public section

/-! # Adjacent exchanges as unique moves in the graph of linear extensions -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}
open Orders Factorizations

variable {p q : List (K.E a)} {i j : Events K a}
  {r s : Extension K a}

theorem realized (r : Extension K a) :
    (K.D a).run (word r.val) (histories K a r).val :=
  (histories_iff _ _).mp rfl

theorem distinct_adjacent (h : word r.val = p ++ i.name :: j.name :: q) : i ≠ j := by
  intro e
  have d := (word_perm r.val).nodup (K.D a).nodup
  rw [h,e] at d
  exact (List.nodup_cons.mp d.of_append_right).1 (List.mem_cons_self ..)

theorem exchange_iff (h : word r.val = p ++ i.name :: j.name :: q) :
    Adjacent M.rule (p.length + 1) (histories K a r).val (histories K a s).val ↔
      word s.val = p ++ j.name :: i.name :: q := by
  have w := realized r
  rw [h] at w
  constructor
  · intro e
    obtain ⟨t,u,x,y,g,b,d⟩ := (K.D a).lift w e
    obtain ⟨rfl,v⟩ := List.append_inj g (Nat.add_right_cancel b)
    have e₁ := List.cons.inj v
    have e₂ := List.cons.inj e₁.2
    rw [← e₁.1,← e₂.1,← e₂.2] at d
    exact (K.D a).named (realized s) d
  intro g
  have z := realized s
  rw [g] at z
  obtain ⟨l,m⟩ := (adjacent_iff ((K.D a).orders w).2).mp ((K.D a).orders z).2
  obtain ⟨_,v,b⟩ := (K.D a).exchange w l m
  exact (K.D a).actual v z ▸ b

theorem exchange (h : word r.val = p ++ i.name :: j.name :: q) :
    (∃! s : Extension K a, Adjacent M.rule (p.length + 1)
      (histories K a r).val (histories K a s).val) ↔ ¬ i ≤ j ∧ ¬ j ≤ i := by
  have w := realized r
  rw [h] at w
  constructor
  · rintro ⟨s,g,_⟩
    have z := realized s
    rw [(exchange_iff h).mp g] at z
    obtain ⟨l,m⟩ := (adjacent_iff ((K.D a).orders w).2).mp ((K.D a).orders z).2
    exact ⟨fun e => l (e.resolve_left (distinct_adjacent h)),
      fun e => m (e.resolve_left (distinct_adjacent h).symm)⟩
  rintro ⟨l,m⟩
  obtain ⟨k,z,b⟩ := (K.D a).exchange w (fun t => l (.inr t)) (fun t => m (.inr t))
  let v : Histories M a := ⟨k,(K.D a).valid.mpr ⟨_,z⟩⟩
  obtain ⟨s,g⟩ := (histories K a).surjective v
  have t : Adjacent M.rule (p.length + 1) (histories K a r).val (histories K a s).val := g.symm ▸ b
  exact ⟨s,t,fun u f => listing_inj (Subtype.ext
    (((exchange_iff h).mp f).trans ((exchange_iff h).mp t).symm))⟩

end
end WeakUnits.Geometry.Occurrence
