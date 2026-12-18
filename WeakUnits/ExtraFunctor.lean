module
public import WeakUnits.ExtraShapes

@[expose] public section

/-! # The two natural inclusions of the original and compressed diagrams -/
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

def raised (f : a.To b) : Hom (extra a) (extra b) := (above f).choose
theorem outer_raised (f : a.To b) : (raised f).outer = (corners f).lifted :=
  (above f).choose_spec.1
theorem projection (f : a.To b) : mul (raised f) (project b) = mul (project a) (image f) :=
  (above f).choose_spec.2

def along (f : a.To b) : (added a).To (added b) where
  leg := raised f
  mem := ⟨(outer_raised f).symm ▸ (corners f).inc,fun _ _ _ => trivial⟩
  comm := by
    change mul (raised f) (mul (project b) (tailMap b)) = mul (project a) (tailMap a)
    rw [← Theta.assoc,projection,Theta.assoc]
    exact congrArg (mul (project a)) (lower f).choose_spec.2.2

theorem old_square (f : a.To b) : mul (leg f) (existing b) = mul (existing a) (raised f) := by
  apply (padded b).cancel
  · change (leg f).outer.comp (existing b).outer = (existing a).outer.comp (raised f).outer
    rw [existing_outer,existing_outer,outer_raised]
    exact (corners f).upper.symm
  rw [Theta.assoc,existing_eq,Theta.assoc,projection,← Theta.assoc (existing a),existing_eq,square]

theorem new_square (f : a.To b) : mul (image f) (inserted b) = mul (inserted a) (raised f) := by
  apply (padded b).cancel
  · change (image f).outer.comp (inserted b).outer = (inserted a).outer.comp (raised f).outer
    rw [inserted_outer,inserted_outer,outer_raised]
    exact (corners f).lower.symm
  rw [Theta.assoc,inserted_eq,Theta.assoc,projection,← Theta.assoc (inserted a),inserted_eq,
    Theta.left,Theta.right]

theorem raised_id (a : Term S) : raised (Slice.unit a) = Theta.unit _ := by
  apply (padded a).cancel
  · rw [outer_raised]
    apply Ordinal.Square.ext (p := index a)
    · exact (corners (Slice.unit a)).upper
    exact (corners (Slice.unit a)).lower.trans (congrArg
      (fun d => d.outer.comp (fresh (index a))) (image_id a))
  rw [projection,image_id,Theta.left,Theta.right]

theorem raised_mul (f : a.To b) (g : b.To c) :
    raised (f.mul g) = mul (raised f) (raised g) := by
  apply (padded c).cancel
  · change _ = (raised f).outer.comp (raised g).outer
    rw [outer_raised,outer_raised,outer_raised]
    apply Ordinal.Square.ext (p := index a)
    · refine (corners (f.mul g)).upper.trans ?_
      exact ((congrArg (Arrow.comp (leg f).outer) (corners g).upper.symm).trans
        (congrArg (fun d => Arrow.comp d (corners g).lifted) (corners f).upper.symm))
    refine (corners (f.mul g)).lower.trans ?_
    refine (congrArg (fun d => d.outer.comp (fresh (index c))) (image_mul f g)).trans ?_
    exact (congrArg (Arrow.comp (image f).outer) (corners g).lower.symm).trans
      (congrArg (fun d => Arrow.comp d (corners g).lifted) (corners f).lower.symm)
  rw [projection,image_mul,Theta.assoc,projection,← Theta.assoc (raised f),projection,Theta.assoc]

def expand (S : Shape C) : Ordinary.Fun (CatAt S) (CatAt S) :=
  ⟨added,along,fun a => Slice.To.ext (raised_id a),fun f g => Slice.To.ext (raised_mul f g)⟩

def oldToNew (S : Shape C) : Bar.Change (Bar.ident (CatAt S)) (expand S) :=
  ⟨fromOld,fun f => Slice.To.ext (old_square f)⟩

def coreToNew (S : Shape C) : Bar.Change (erase S) (expand S) :=
  ⟨fromCore,fun f => Slice.To.ext (new_square f)⟩

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
