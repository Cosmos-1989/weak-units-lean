module
public import WeakUnits.RelativeStrings

@[expose] public section

/-! # The simplicial replacement of the diagram of representables on the punctured index -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Replacements

/-- A simplex of the homotopy colimit at x. The map is a section
of the first representable in a string of presentations. -/
structure Frame (D : Part P) (x : C.Obj) (n : Nat) where
  path : Bar.String (index D) n
  leg : C.hom x path.first.src

namespace Frame

theorem ext {r s : Frame D x n} (e : r.path = s.path) (v : HEq r.leg s.leg) : r = s := by
  cases r
  cases s
  cases e
  cases eq_of_heq v
  rfl

def label (p : Frame D x n) := P.res p.leg p.path.first.label

def change (u : Arrow m n) (p : Frame D x n) : Frame D x m :=
  ⟨p.path.res u,C.mul p.leg (p.path.front u).val⟩

def pull (f : C.hom x y) (p : Frame D y n) : Frame D x n :=
  ⟨p.path,C.mul f p.leg⟩

theorem label_change (u : Arrow m n) (p : Frame D x n) : (p.change u).label = p.label :=
  (P.comp _ _ _).symm.trans (congrArg (P.res p.leg) (p.path.front u).property)

theorem label_pull (f : C.hom x y) (p : Frame D y n) :
    (p.pull f).label = P.res f p.label := (P.comp _ _ _).symm

theorem ident (p : Frame D x n) : p.change (Arrow.ident n) = p := by
  refine ext rfl (heq_of_eq ?_)
  exact (congrArg (C.mul p.leg) (congrArg Subtype.val p.path.front_id)).trans (C.right _)

theorem comp (u : Arrow k m) (v : Arrow m n) (p : Frame D x n) :
    (p.change v).change u = p.change (u.comp v) := by
  refine ext rfl (heq_of_eq ?_)
  exact (C.assoc _ _ _).trans (congrArg (C.mul p.leg) (congrArg Subtype.val (p.path.front_mul u v)))

end Frame

def fullBar (D : Part P) : Pre C where
  obj x := ⟨Frame D x,Frame.change,Frame.ident,Frame.comp⟩
  act f := ⟨Frame.pull f,fun _ _ => Frame.ext rfl (heq_of_eq (C.assoc _ _ _).symm)⟩
  ident p := Frame.ext rfl (heq_of_eq (C.left p.leg))
  comp f g p := Frame.ext rfl (heq_of_eq (C.assoc f g p.leg).symm)

def evaluate (D : Part P) : Transform (fullBar D) P.const :=
  ⟨fun _ => ⟨Frame.label,Frame.label_change⟩,Frame.label_pull⟩

end Replacements

end WeakUnits.Theta.Attachment
