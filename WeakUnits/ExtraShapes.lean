module
public import WeakUnits.ErasedShapes

@[expose] public section

/-! # A second copy at the beginning of every cluster of equal vertices -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Repetition

open Ordinal (size old fresh down)
variable {a b c : Term S}

abbrev index (a : Term S) := (contraction a).outer

def extra (a : Term S) : Shape C :=
  ⟨size (index a),(exact_padding (base a) (down (index a)) (Ordinal.surj _)).choose⟩

theorem chosen (a : Term S) : ∃ r : Hom (extra a) (base a),
    Padded r ∧ r.outer = down (index a) :=
  (exact_padding (base a) (down (index a)) (Ordinal.surj _)).choose_spec

def project (a : Term S) : Hom (extra a) (base a) := (chosen a).choose
theorem padded (a : Term S) : Padded (project a) := (chosen a).choose_spec.1
theorem index_project (a : Term S) : (project a).outer = down (index a) := (chosen a).choose_spec.2

def added (a : Term S) : Term S :=
  ⟨extra a,mul (project a) (tailMap a),trivial⟩

theorem orig (a : Term S) : ∃ v : Hom (shape a) (extra a),
    v.outer = old (index a) ∧ mul v (project a) = contraction a :=
  (padded a).cartesian _ _ ((congrArg (Arrow.comp _) (index_project a)).trans (Ordinal.down_old _))

theorem copy (a : Term S) : ∃ v : Hom (base a) (extra a),
    v.outer = fresh (index a) ∧ mul v (project a) = Theta.unit (base a) :=
  (padded a).cartesian _ _ ((congrArg (Arrow.comp _) (index_project a)).trans (Ordinal.down_fresh _))

def existing (a : Term S) : Hom (shape a) (extra a) := (orig a).choose
def inserted (a : Term S) : Hom (base a) (extra a) := (copy a).choose

theorem existing_outer (a : Term S) : (existing a).outer = old (index a) := (orig a).choose_spec.1
theorem inserted_outer (a : Term S) : (inserted a).outer = fresh (index a) := (copy a).choose_spec.1
theorem existing_eq (a : Term S) : mul (existing a) (project a) = contraction a := (orig a).choose_spec.2
theorem inserted_eq (a : Term S) : mul (inserted a) (project a) = Theta.unit _ := (copy a).choose_spec.2

def fromOld (a : Term S) : a.To (added a) :=
  ⟨existing a,⟨(existing_outer a).symm ▸ Ordinal.old_inc _,fun _ _ _ => trivial⟩,
    (Theta.assoc _ _ _).symm.trans ((congrArg (fun g => mul g _) (existing_eq a)).trans (factors a))⟩

def fromCore (a : Term S) : (core a).To (added a) :=
  ⟨inserted a,⟨(inserted_outer a).symm ▸ Ordinal.fresh_inc _,fun _ _ _ => trivial⟩,
    (Theta.assoc _ _ _).symm.trans ((congrArg (fun g => mul g _) (inserted_eq a)).trans (Theta.left _))⟩

def corners (f : a.To b) : Ordinal.Square (index a) (index b) :=
  ⟨(leg f).outer,(image f).outer,f.mem.1,(lower f).choose_spec.1,
    congrArg Hom.outer (square f).symm⟩

theorem above (f : a.To b) : ∃ v : Hom (extra a) (extra b),
    v.outer = (corners f).lifted ∧ mul v (project b) = mul (project a) (image f) := by
  apply (padded b).cartesian
  change _ = (project a).outer.comp (image f).outer
  rw [index_project,index_project]
  exact (corners f).projects

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
