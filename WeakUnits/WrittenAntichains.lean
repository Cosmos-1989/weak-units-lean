module
public import WeakUnits.ScriptIdentification
public import WeakUnits.BarGenerators

@[expose] public section

/-! # Simultaneous contexts, their initial fillings and their enlarged diagrams -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

/-- Marked holes become the extra boxes, ordinary boxes keep their names. -/
def Draws (C : Cube Z I) (z : Cell Z.enlarged) : Prop :=
  ∃ (p : Path (slots P (Z.arity C.rule)).rules) (q : Path Z.enlarged),
    C.ctx.cell = Cell.ofPath p ∧ z = Cell.ofPath q ∧ q.src = p.src ∧
    q.steps = p.steps.map (fun a => ⟨a.left,Sum.map C.rule id a.rule,a.right⟩)

def Starts (C : Cube Z I) (x : Cell P) : Prop :=
  ∃ (p : Path (slots P (Z.arity C.rule)).rules) (q : Path P),
    C.ctx.cell = Cell.ofPath p ∧ x = Cell.ofPath q ∧ q.src = p.src ∧
    q.steps = p.steps.flatMap fun a => frame (P := P) a.left a.right
      (match a.rule with
       | .inl j => ((Z.side false).insert (C.rule j)).steps
       | .inr b => [⟨[],b,[]⟩])

def Follows [DecidableEq I] (C : Cube Z I) : (I → Bool) → Script Z I → Prop
  | _, [] => True
  | s, (i,a)::l => Edge C s i a ∧ Follows C (fun j => if j = i then true else s j) l

def Reads [DecidableEq I] (z : Cell Z.enlarged) (x : Cell P) (p : Script Z I) : Prop :=
  Enumerates (labels p) ∧ ∃ C : Cube Z I,
    Draws C z ∧ Starts C x ∧ Follows C (fun _ => false) p

theorem draws_iff (C : Cube Z I) (z : Cell Z.enlarged) : Draws C z ↔ C.flat = z := by
  constructor
  · rintro ⟨p,q,e,rfl,h,t⟩
    rw [C.flat_path e]
    exact (Cell.eq.mpr ⟨h,by rw [t]; exact .refl _⟩).symm
  rintro rfl
  obtain ⟨p,e,_⟩ := C.ctx.valid
  exact ⟨p,_,e,C.flat_path e,rfl,rfl⟩

theorem starts_iff (C : Cube Z I) : Starts C x ↔ C.vertex Cube.zero = x := by
  let F := (Z.entry C.rule Cube.zero).plug
  have u (p : Path (slots P (Z.arity C.rule)).rules) :
      (F.path p).steps = p.steps.flatMap fun t => frame (P := P) t.left t.right
        (match t.rule with
         | .inl j => ((Z.side false).insert (C.rule j)).steps
         | .inr b => [⟨[],b,[]⟩]) := by
    change List.flatMap F.one _ = _
    congr 1
    funext t
    rcases t with ⟨_,j|b,_⟩ <;> rfl
  change _ ↔ F.act C.ctx.cell = x
  constructor
  · rintro ⟨p,q,e,rfl,h,t⟩
    rw [e,Fill.act_mk]
    exact (Cell.eq.mpr ⟨h,by rw [t,u]; exact .refl _⟩).symm
  rintro rfl
  obtain ⟨p,r,_⟩ := C.ctx.valid
  exact ⟨p,F.path p,r,by rw [r,Fill.act_mk],rfl,u p⟩

theorem follows_iff [DecidableEq I] (C : Cube Z I) (s : I → Bool) :
    Follows C s p ↔ C.script s (labels p) = p := by
  induction p generalizing s with
  | nil => exact ⟨fun _ => rfl,fun _ => trivial⟩
  | cons a p ih =>
    rcases a with ⟨i,a⟩
    simp only [Follows,edge_iff,ih,labels_cons,Cube.script,List.cons.injEq,Prod.mk.injEq,true_and]
    rfl

end WeakUnits.Rewriting.Syntax
