module
public import WeakUnits.FreeThree

@[expose] public section

/-!
# A free model and its embedded enlarged alphabet

This formulation of the universal property only mentions raw
generator assignments, strict operations on the target, and
evaluation of two-dimensional histories.
-/
namespace WeakUnits.Rewriting
open Axis Cube

variable {P : Rules} {Z : Three P} {M N : Strict3 P.Edge}

structure Values (Z : Three P) (M : Strict3 P.Edge) where
  low : Assignment P M.low
  high : Assignment Z.enlarged M.high
  old : ∀ b, high.gen (.inr b) = M.e.app (low.gen b)
  fromGen : ∀ z, M.s.app (high.gen (.inl z)) =
    low.eval ((Z.side false).insert z).steps ((Z.side false).insert z).dst
  toGen : ∀ z, M.t.app (high.gen (.inl z)) =
    low.eval ((Z.side true).insert z).steps ((Z.side true).insert z).dst

structure Prolongs (F : Values Z M) (G : Values Z N)
    (l : Algebra.Hom M.low N.low) (h : Algebra.Hom M.high N.high) : Prop where
  low : ∀ b, l.app (F.low.gen b) = G.low.gen b
  high : ∀ z, h.app (F.high.gen (.inl z)) = G.high.gen (.inl z)
  s : ∀ a, N.s.app (h.app a) = l.app (M.s.app a)
  t : ∀ a, N.t.app (h.app a) = l.app (M.t.app a)
  e : ∀ a, h.app (M.e.app a) = N.e.app (l.app a)
  top : ∀ a b, M.t.app a = M.s.app b → h.app (M.top a b) = N.top (h.app a) (h.app b)

def InitialValues (F : Values Z M) := ∀ (N : Strict3 P.Edge) (G : Values Z N),
  ∃ (l : Algebra.Hom M.low N.low) (h : Algebra.Hom M.high N.high),
    Prolongs F G l h ∧ ∀ l' h', Prolongs F G l' h' →
      (∀ x, l'.app x = l.app x) ∧ ∀ y, h'.app y = h.app y

def FaithfulLetters {A : Algebra P.Edge} (F : Assignment P A) :=
  ∀ p q : Path P, F.eval p.steps p.dst = F.eval q.steps q.dst ↔
    p.src = q.src ∧ Exchange p.steps q.steps

namespace Values

def assignment (F : Values Z M) : Assign3 Z M :=
  ⟨F.low,fun z => F.high.gen (.inl z),F.fromGen,F.toGen⟩

noncomputable def canonical (Z : Three P) : Values Z (strict Z) where
  low := (Algebra.Hom.ident (free P)).boxes
  high := (raiseHom Z).boxes
  old b := by
    have e : (ordinary P Z.shape).fill.act (Cell.box P b) =
        Cell.box Z.enlarged (.inr b) := Fill.box _ _
    change (raiseArrow (Z := Z) (Cell.box Z.enlarged (.inr b))).val = Cell3.id (Cell.box P b)
    rw [← e,raise_old]
  fromGen z := by
    let H := Algebra.Hom.ident (free P)
    have e := congrFun H.extension.unique (Cell.ofPath ((Z.side false).insert z))
    change (raiseArrow (Z := Z) (Cell.box Z.enlarged (.inl z))).val.src = _
    rw [raise_new]; exact (atom_side Z z false).trans e
  toGen z := by
    let H := Algebra.Hom.ident (free P)
    have e := congrFun H.extension.unique (Cell.ofPath ((Z.side true).insert z))
    change (raiseArrow (Z := Z) (Cell.box Z.enlarged (.inl z))).val.dst = _
    rw [raise_new]; exact (atom_side Z z true).trans e

theorem atom_letter (Z : Three P) (z : Z.shape.Box) :
    (canonical Z).high.gen (.inl z) = Cell3.single (atom Z z) := raise_new _ _

theorem initial (Z : Three P) : InitialValues (canonical Z) := by
  intro M F
  let G := F.assignment
  refine ⟨F.low.hom,G.hom,?_,?_⟩
  · refine ⟨F.low.extends_value.box,?_,G.value_src,G.value_dst,G.value_id,fun _ _ h => G.value_seq h⟩
    intro z
    rw [atom_letter]; exact G.extends_value.gen z
  intro l h k
  have low : Extends F.low l.app := ⟨l.src,l.dst,l.unit,l.seq,l.tensor,k.low⟩
  have t := congrFun low.unique
  have high : Extends3 G h.app := {
    source := fun a => (k.s a).trans (t _)
    target := fun a => (k.t a).trans (t _)
    unit := fun a => (k.e a).trans (congrArg M.e.app (t _))
    seq := fun u => k.top _ _ u
    lower := by
      intro d a b e
      cases d
      · exact h.tensor _ _
      · exact h.seq _ _ e
    gen := fun z => (congrArg h.app (atom_letter Z z).symm).trans (k.high z) }
  exact ⟨t,congrFun high.unique⟩

theorem faithful {A : Algebra P.Edge} (f : Algebra.Hom (free P) A)
    (i : Function.Injective f.app) : FaithfulLetters f.boxes := by
  intro p q
  change f.boxes.value (Cell.ofPath p) = f.boxes.value (Cell.ofPath q) ↔ _
  rw [← f.extension.unique]
  exact (show f.app (Cell.ofPath p) = f.app (Cell.ofPath q) ↔ Cell.ofPath p = Cell.ofPath q from
    ⟨fun e => i e,congrArg f.app⟩).trans Cell.eq

end Values

/-- The two free two-dimensional alphabets both embed faithfully.
The second includes one new symbol for each three-generator. -/
theorem free_with_letters (Z : Three P) :
    ∃ (M : Strict3 P.Edge) (F : Values Z M),
      InitialValues F ∧ FaithfulLetters F.low ∧ FaithfulLetters F.high := by
  refine ⟨strict Z,Values.canonical Z,Values.initial Z,
    Values.faithful (Algebra.Hom.ident _) (fun _ _ h => h),?_⟩
  apply Values.faithful (P := Z.enlarged) (raiseHom Z)
  intro x y h
  have t : raiseArrow (Z := Z) x = raiseArrow y := Subtype.ext h
  exact (flatten_raise x).symm.trans ((congrArg flatten t).trans (flatten_raise _))

end WeakUnits.Rewriting
