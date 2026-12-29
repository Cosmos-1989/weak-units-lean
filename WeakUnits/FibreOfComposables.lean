module
public import WeakUnits.CommonStringLabel

@[expose] public section

/-! # Prescribed-label composable strings and fibrewise detection of the Segal condition -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Simp Map KanObject KanFibration Arrow HEquiv SimpIso)
open Entire (represented)
open Entire.Saturation (rep)
noncomputable section
namespace OverConstant
variable {C : Cat} {W X Y : Pre C} {S K L : Simp} {x y : C.Obj} {n m : Nat}
open Normalize (constant)
namespace Outer
open Prolong (graph read Segal)
open Prolong.Full (rows)
open Pasting (StringDiagram)
variable {T U : Pre (delta C)} (p : Family T S)

def strings (n : Nat) (x : C.Obj) (s : S.obj 0) :
    SimpIso (Pasting.Arc.fibre (label p n x) s).toSimp
      (graph (rows (p.fibre s)) n x).strings where
  to :=
    { app := fun t => ⟨fun i => ⟨t.val.vertex i,(same_label p t.val i).trans t.property⟩,
        fun i => ⟨t.val.column i,(edge_label p t.val i).trans t.property⟩,
        fun i => Subtype.ext (t.val.left i),fun i => Subtype.ext (t.val.right i)⟩
      natural := fun _ _ => StringDiagram.Entry.ext
        (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl) }
  inv :=
    { app := fun t => ⟨⟨fun i => (t.vertex i).val,fun i => (t.column i).val,
        fun i => congrArg Subtype.val (t.left i),fun i => congrArg Subtype.val (t.right i)⟩,
        (t.vertex 0).property⟩
      natural := fun _ _ => Subtype.ext (StringDiagram.Entry.ext (fun _ => rfl) (fun _ => rfl)) }
  left _ := Subtype.ext (StringDiagram.Entry.ext (fun _ => rfl) (fun _ => rfl))
  right _ := StringDiagram.Entry.ext (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)

theorem over (n : Nat) (x : C.Obj) (t : (T.obj (n,x)).obj m) :
    (label p n x).app ((read (rows T) n x).app t) = (p.proj.val (n,x)).app t :=
  at_vertex p (x := x) 0 t

theorem segal (k : KanObject S) (h : ∀ s, Segal (rows (p.fibre s))) :
    Segal (rows T) := by
  intro n x
  apply Pasting.MappingPath.by_fibres (f := read (rows T) n x) (g := Pasting.identity S)
    (p.proj.val (n,x)) (label p n x) (over p n x) (p.kan _) (label_kan p n x)
    k k ⟨Pasting.identity _,.refl _,.refl _⟩
  intro s
  apply HEquiv.cancel_right (HEquiv.of_iso (strings p n x s))
  exact h s n x

theorem segal_iff (k : KanObject S) :
    Segal (rows T) ↔ ∀ s, Segal (rows (p.fibre s)) := by
  refine ⟨?_,segal p k⟩
  intro h s n x
  exact (Pasting.Over.equiv (f := read (rows T) n x) (g := Pasting.identity S)
    (p.proj.val (n,x)) (label p n x) (over p n x) (x := s) rfl
    (p.kan _) (label_kan p n x) k k (h _ _) ⟨Pasting.identity _,.refl _,.refl _⟩).comp
      (HEquiv.of_iso (strings p n x s))

end Outer
end OverConstant
end
end WeakUnits.Theta.Positive.Rect.Algebra
