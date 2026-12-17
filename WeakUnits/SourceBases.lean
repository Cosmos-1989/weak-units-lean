module
public import WeakUnits.AlgebraBases

@[expose] public section

/-! # Finite bases for a three-arrow by restriction to its two-source -/
namespace WeakUnits.Interval.Chain
variable {C D : Type} {A : Category C} {n : Nat}

theorem recover_parts (F : C → D)
    (rigid : ∀ {a b c d e}, A.Seq a b e → A.Seq c d e → F a = F c → F b = F d → a = c ∧ b = d)
    {p q : Chain A n} (h : p.total = q.total)
    (k : ∀ i j u v, F (p.part i j u v) = F (q.part i j u v)) : p = q := by
  apply eq_edge _ (congrArg A.src h)
  intro i
  have r := p.cut i.val (Nat.le_of_lt i.isLt)
  rw [h] at r
  have s := (rigid r (q.cut _ _) (k _ _ _ _) (k _ _ _ _)).2
  have t := p.join i.val (i.val+1) n (Nat.le_succ _) i.isLt (Nat.le_refl _)
  rw [s] at t
  exact (rigid t (q.join _ _ _ _ _ _) (k _ _ _ _) (k _ _ _ _)).1

end WeakUnits.Interval.Chain

namespace WeakUnits.Rewriting
open Interval Stack Theta Axis Join
variable {P : Rules} {Z : Three P} {X : Stack.Board} {a : Cell3 Z}

theorem source_reflects (Z : Three P) : (threeSource Z).Reflects :=
  fun b g => ((spaceLength Z).zero b).mp (((planeLength P).zero _).mpr g)

theorem source_rigid (p q : Label (strict Z).high.stack X) (h : p.base.total = q.base.total)
    (e : (threeSource Z).panel p = (threeSource Z).panel q) : p = q := by
  have r : p.base = q.base := by
    apply Chain.recover_parts Cell3.src _ h
    · intro i j u v
      exact ((threeSource Z).base p i j u v).symm.trans
        (by rw [e]; exact (threeSource Z).base q _ _ _ _)
    intro a b c d _ m n i j
    exact lower_inj (d := horizontal) (a := a) (b := b) (c := c) (f := d)
      trivial i j (m.2.trans n.2.symm)
  refine Enriched.Panel.ext (fun _ _ => rfl) ?_
  intro i
  have g : (p.string i).total = (q.string i).total := by
    rw [← Label.base_edge,← Label.base_edge,r]
  apply Chain.recover_parts Cell3.src _ g
  · intro k l u v
    exact congrArg (fun w : Label (free P).stack X => (w.string i).part k l u v) e
  intro a b c d _ m n i j
  exact lower_inj (d := vertical) (a := a) (b := b) (c := c) (f := d)
    m.1 i j (m.2.trans n.2.symm)

abbrev SpaceBase (a : Cell3 Z) := Over (strict Z).high.stack a

noncomputable def sourceBase (p : SpaceBase a) : Over (free P).stack a.src :=
  (threeSource Z).project (source_reflects Z) rfl p

theorem sourceBase_inj : Function.Injective (sourceBase (a := a)) := by
  rintro ⟨x,p,r,_,_⟩ ⟨y,q,s,_,_⟩ k
  have t : (⟨x,(threeSource Z).panel p⟩ : Σ X, Label (free P).stack X) =
      ⟨y,(threeSource Z).panel q⟩ :=
    congrArg (fun u : Over (free P).stack a.src => (⟨u.shape,u.label⟩ : Σ X, Label (free P).stack X)) k
  obtain ⟨rfl,h⟩ := Sigma.mk.inj t
  obtain rfl := source_rigid p q (r.trans s.symm) (eq_of_heq h)
  rfl

theorem space_base_finite (a : Cell3 Z) : FiniteOrder (Over.all (strict Z).high.stack a) := by
  have g := plane_finite a.src
  have m {p q : SpaceBase a} (e : p.Refines q) : (sourceBase p).Refines (sourceBase q) :=
    (threeSource Z).mono _ _ e
  exact ⟨fun _ _ e f => sourceBase_inj (g.antisymm _ _ (m e) (m f)),
    Listed.embed g.finite sourceBase (fun _ _ e => sourceBase_inj e)⟩

end WeakUnits.Rewriting
