module
public import WeakUnits.ProductBoundary

@[expose] public section

/-! # The two lower products and insertion of a context in one slot -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

def Composes (d : Axis) (x y z : Cell P) : Prop :=
  ∃ p q r, x = Cell.ofPath p ∧ y = Cell.ofPath q ∧ z = Cell.ofPath r ∧
    match d with
    | .horizontal => r.src = p.src ++ q.src ∧
        r.steps = frame [] q.src p.steps ++ frame p.dst [] q.steps
    | .vertical => p.dst = q.src ∧ r.src = p.src ∧ r.steps = p.steps ++ q.steps

/-- Add the idle cell to the context. Its boxes use the right summand
so that only the original hole remains open. -/
def Mounted (w : Slot) (y : Cell P) (a b : Action Z) : Prop :=
  ∃ (q : Path P) (u : Path (slots P (Z.arity a.rule)).rules)
      (t : Context P (Z.arity a.rule)),
    y = Cell.ofPath q ∧ u.src = q.src ∧
    u.steps = q.steps.map (fun s => ⟨s.left,.inr s.rule,s.right⟩) ∧ b = ⟨a.rule,t⟩ ∧
    if w.second then Composes w.axis (Cell.ofPath u) a.ctx.cell t.cell
    else Composes w.axis a.ctx.cell (Cell.ofPath u) t.cell

theorem composes_iff {z : Cell P} : Composes d x y z ↔ d.Fits x y ∧ z = d.prod x y := by
  constructor
  · rintro ⟨p,q,r,rfl,rfl,rfl,k⟩
    cases d with
    | horizontal =>
      obtain ⟨e,t⟩ := k
      exact ⟨trivial,(Cell.eq (p := r) (q := p.tensor q)).mpr ⟨e,by rw [t]; exact .refl _⟩⟩
    | vertical =>
      obtain ⟨a,e,t⟩ := k
      exact ⟨a,((Cell.eq (p := r) (q := p.seq q a)).mpr ⟨e,by rw [t]; exact .refl _⟩).trans
        (Cell.seq_mk p q a).symm⟩
  rintro ⟨k,rfl⟩
  obtain ⟨p,rfl⟩ := x.rep
  obtain ⟨q,rfl⟩ := y.rep
  refine ⟨p,q,d.path p q k,rfl,rfl,d.prod_mk p q k,?_⟩
  cases d
  · exact ⟨rfl,rfl⟩
  exact ⟨k,rfl,rfl⟩

theorem mounted_iff {a b : Action Z} : Mounted w y a b ↔ w.Ok a y ∧ b = w.mount y a := by
  let r := ordinary P (Z.arity a.rule)
  constructor
  · rintro ⟨q,u,t,rfl,e,g,rfl,v⟩
    have c : Cell.ofPath u = r.fill.act (Cell.ofPath q) := by
      rw [Fill.act_mk,Rename.fill_path]
      exact Cell.eq.mpr ⟨e,by rw [g]; exact .refl _⟩
    rw [c] at v
    have l : w.Ok a (Cell.ofPath q) ∧ t.cell = w.prod a.ctx.cell (r.fill.act (Cell.ofPath q)) := by
      cases h : w.second <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,composes_iff] at v <;>
        simpa only [Slot.Ok,Slot.Fits,Slot.prod,h,Bool.false_eq_true,ite_false,ite_true,r] using v
    exact ⟨l.1,congrArg (Cube.mk a.rule) (Context.ext (l.2.trans l.1.cell.symm))⟩
  rintro ⟨h,rfl⟩
  obtain ⟨q,rfl⟩ := y.rep
  refine ⟨q,r.path q,(w.mount _ a).ctx,rfl,rfl,rfl,rfl,?_⟩
  rw [← Rename.fill_path,← Fill.act_mk,h.cell]
  have t : w.Fits a.ctx.cell (r.fill.act (Cell.ofPath q)) := h
  cases e : w.second <;>
    simp only [e,composes_iff,Slot.prod,Slot.Fits,Bool.false_eq_true,ite_false,ite_true] at t ⊢ <;>
    exact ⟨t,rfl⟩

end WeakUnits.Rewriting.Syntax
