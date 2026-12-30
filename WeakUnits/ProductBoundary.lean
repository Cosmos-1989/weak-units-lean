module
public import WeakUnits.ProductNames
public import WeakUnits.SquareSyntax

@[expose] public section

/-! # Boundaries of actions by filling their only hole -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

/-- Read the printed context, replacing the open hole by the chosen
side of its three-generator. Ordinary boxes stay unchanged. -/
def BoundaryAt (a : Action Z) (i : Bool) (x : Cell P) : Prop :=
  ∃ (p : Path (slots P (Z.arity a.rule)).rules) (q : Path P),
    a.ctx.cell = Cell.ofPath p ∧ x = Cell.ofPath q ∧ q.src = p.src ∧
    q.steps = p.steps.flatMap fun t => frame (P := P) t.left t.right
      (match t.rule with
       | .inl j => ((Z.side i).insert (a.rule j)).steps
       | .inr b => [⟨[],b,[]⟩])

inductive Executes : Cell P → Script Z I → Cell P → Prop
  | nil (x : Cell P) : Executes x [] x
  | cons {x y z : Cell P} {l : Script Z I} {i : I} {a : Action Z} : BoundaryAt a false x → BoundaryAt a true y →
      Executes y l z → Executes x ((i,a)::l) z

theorem boundary_iff (a : Action Z) (i : Bool) :
    BoundaryAt a i x ↔ x = a.atSide i := by
  let F := (Z.entry a.rule (fun _ => i)).plug
  have u (p : Path (slots P (Z.arity a.rule)).rules) :
      (F.path p).steps = p.steps.flatMap fun t => frame (P := P) t.left t.right
        (match t.rule with
         | .inl j => ((Z.side i).insert (a.rule j)).steps
         | .inr b => [⟨[],b,[]⟩]) := by
    change List.flatMap F.one _ = _
    congr 1
    funext t
    rcases t with ⟨_,j|b,_⟩ <;> rfl
  change _ ↔ x = F.act a.ctx.cell
  constructor
  · rintro ⟨p,q,e,rfl,t,r⟩
    rw [e,Fill.act_mk]
    exact Cell.eq.mpr ⟨t,by rw [r,u]; exact .refl _⟩
  intro h
  obtain ⟨p,r,_⟩ := a.ctx.valid
  exact ⟨p,F.path p,r,h.trans (by rw [r,Fill.act_mk]),rfl,u p⟩

theorem executes_iff : Executes x p x' ↔ Run3 x (plain p) x' := by
  induction p generalizing x with
  | nil =>
    exact ⟨fun h => by cases h; exact .nil _,fun h => by cases h; exact .nil _⟩
  | cons z p ih =>
    rcases z with ⟨i,a⟩
    constructor
    · intro h
      cases h with
      | cons e g k =>
        rw [boundary_iff] at e g
        subst_vars
        exact .cons rfl (ih.mp k)
    intro h
    obtain ⟨l,r⟩ := Run3.cons_iff.mp h
    exact .cons ((boundary_iff _ _).mpr l) ((boundary_iff _ _).mpr rfl) (ih.mpr r)

end WeakUnits.Rewriting.Syntax
