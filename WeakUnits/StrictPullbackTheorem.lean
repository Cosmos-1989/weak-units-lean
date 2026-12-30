module
public import WeakUnits.StrictCoverStability

@[expose] public section

/-! # Pullback along a cellular cover with the four unit actions -/
namespace WeakUnits.Cells.StrictMap
open Theta.Indexed (CoversAll)
variable {A B C : Four.{0}}

theorem pullback_cover (p : StrictMap A C) (q : StrictMap B C)
    (k : Unital p) (h : CoversAll q) :
    ∃ T : Four.{0}, ∃ (u : StrictMap T A) (v : StrictMap T B),
      u.seq p = v.seq q ∧ CoversAll u ∧ Unital u ∧ Unital v ∧
      (CoversAll p → CoversAll v) ∧
      ∀ (D : Four.{0}) (a : StrictMap D A) (b : StrictMap D B),
        a.seq p = b.seq q → ∃ f : StrictMap D T,
          f.seq u = a ∧ f.seq v = b ∧ (Unital f ↔ Unital a) ∧
          ∀ g : StrictMap D T, g.seq u = a → g.seq v = b → g = f := by
  let P := BaseChange.product p q
  refine ⟨P.src,P.fst,P.snd,P.comm,P.covers h,(P.covers h).unital,P.unital k h,P.covers_right,?_⟩
  intro D a b e
  obtain ⟨f,l,r⟩ := P.lift a b e
  refine ⟨f,l,r,?_,fun g s t => P.unique (s.trans l.symm) (t.trans r.symm)⟩
  rw [← l]
  exact ⟨fun c => unital_seq c (P.covers h).unital,P.lift_unital h⟩

end WeakUnits.Cells.StrictMap
