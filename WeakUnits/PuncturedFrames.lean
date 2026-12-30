module
public import WeakUnits.PuncturedOperators
public import WeakUnits.SimplicialLevels

@[expose] public section

/-! # Strings of refinements with a section of the first chart -/
namespace WeakUnits.Theta.Presentation
open Site CutMaps CutMaps.Nerve Descent
open Pasting (Simp Arrow)
noncomputable section
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S) {m n k : Nat} {x y z : C.Obj}

structure Frame (D : Presentation S A I) (x : C.Obj) (n : Nat) where
  path : Simplex I n
  leg : C.hom x (D.src (first path))

namespace Frame
variable {D}

theorem ext {r s : Frame D x n} (e : r.path = s.path) (v : HEq r.leg s.leg) : r = s := by
  cases r
  cases s
  cases e
  cases eq_of_heq v
  rfl

def label (p : Frame D x n) := X.res p.leg (D.label (first p.path))

def change (u : Arrow m n) (p : Frame D x n) : Frame D x m :=
  ⟨thenMap (ordinalOp u) p.path,
    C.mul p.leg (D.operator (le_all p.path (first (ordinalOp u))))⟩

def pull (f : C.hom x y) (p : Frame D y n) : Frame D x n :=
  ⟨p.path,C.mul f p.leg⟩

theorem label_change (u : Arrow m n) (p : Frame D x n) : (p.change u).label = p.label :=
  (X.comp p.leg _ _).symm.trans (congrArg (X.res p.leg) (D.value (le_all p.path _)))

theorem label_pull (f : C.hom x y) (p : Frame D y n) :
    (p.pull f).label = X.res f p.label := (X.comp _ _ _).symm

theorem proper (p : Frame D x n) : A.has p.label ↔ (S.proper (D.src (first p.path))).has p.leg :=
  (D.boundary _ p.leg).trans (S.proper_iff _).symm

include H

theorem ident (p : Frame D x n) : p.change (Arrow.ident n) = p := by
  refine ext rfl (heq_of_eq ?_)
  exact (congrArg (C.mul p.leg) (D.operator_id H _)).trans (C.right _)

theorem comp (u : Arrow k m) (v : Arrow m n) (p : Frame D x n) :
    (p.change v).change u = p.change (u.comp v) := by
  refine ext rfl (heq_of_eq ?_)
  exact (C.assoc _ _ _).trans (congrArg (C.mul p.leg) (D.operator_comp H
    (le_all p.path (first (ordinalOp v))) (le_all (p.change v).path (first (ordinalOp u)))))

end Frame

def fullBar : Pre C where
  obj x := ⟨Frame D x,Frame.change,Frame.ident H,Frame.comp H⟩
  act f := ⟨Frame.pull f,fun _ _ => Frame.ext rfl (heq_of_eq (C.assoc _ _ _).symm)⟩
  ident p := Frame.ext rfl (heq_of_eq (C.left p.leg))
  comp f g p := Frame.ext rfl (heq_of_eq (C.assoc f g p.leg).symm)

def evaluate : Transform (D.fullBar H) X.const :=
  ⟨fun _ => ⟨Frame.label,Frame.label_change⟩,Frame.label_pull⟩

end
end WeakUnits.Theta.Presentation
