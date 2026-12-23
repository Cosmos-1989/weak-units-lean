module
public import WeakUnits.PlaneFaces

@[expose] public section

/-! # Reassociation and rectangular interchange with existential intermediate pieces -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {x y z t r s u v a b c f g l m : Piece V}

theorem h_assoc (p : H x y a) (q : H a z b) : ∃ c, H y z c ∧ H x c b := by
  obtain ⟨c,s⟩ := Product.across (p.horizontal.1.line.2.2.symm.trans q.horizontal.1.line.2.1)
  exact ⟨_,s,p.assoc q s⟩

theorem h_reverse (p : H y z c) (q : H x c b) : ∃ a, H x y a ∧ H a z b := by
  obtain ⟨a,s⟩ := Product.across (q.horizontal.1.line.2.1.trans p.horizontal.1.line.1)
  exact ⟨_,s,s.unassoc p q⟩

theorem v_assoc (p : Vt x y a) (q : Vt a z b) : ∃ c, Vt y z c ∧ Vt x c b := by
  obtain ⟨c,s⟩ := Product.down (p.vertical.2.2.symm.trans q.vertical.2.1)
  exact ⟨_,s,p.assoc q s⟩

theorem v_reverse (p : Vt y z c) (q : Vt x c b) : ∃ a, Vt x y a ∧ Vt a z b := by
  obtain ⟨a,s⟩ := Product.down (q.vertical.2.1.trans p.vertical.1)
  exact ⟨_,s,s.unassoc p q⟩

theorem square (p : Vt x y a) (q : Vt z t b) (r : H a b c) :
    ∃ u v, H x z u ∧ H y t v ∧ Vt u v c := by
  obtain ⟨u,s⟩ := Product.across (x := x) (y := z) (by
    rw [← p.vertical.1,← q.vertical.1]
    exact r.horizontal.1.line.2.1)
  obtain ⟨v,f⟩ := Product.across (x := y) (y := t) (by
    change y.tgt.tgt = t.tgt.src
    rw [← p.vertical.2.2,← q.vertical.2.2]
    exact r.horizontal.2.line.2.1)
  exact ⟨_,_,s,f,p.interchange (by decide) q r s f⟩

theorem square_back (p : H x z a) (q : H y t b) (r : Vt a b c)
    (e : x.tgt = y.src) (f : z.tgt = t.src) :
    ∃ u v, Vt x y u ∧ Vt z t v ∧ H u v c := by
  obtain ⟨u,s⟩ := Product.down e
  obtain ⟨v,w⟩ := Product.down f
  exact ⟨_,_,s,w,s.exchange (by decide) w p q r⟩

end
end WeakUnits.Cells.Plane
