module
public import WeakUnits.MarkedLift
public import WeakUnits.EdgeCompression

@[expose] public section

/-! # Lifting a marking at vertices only requires objectwise Kan complexes -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Marks
variable {B : Collapses C} (A : Marks B X)
open Pasting (KanObject KanFibration discrete)
open Pasting.Arc (atEnd Rel)
open Pasting.Cylinder (const)

theorem path {d : Map K L} (k : KanObject L) {t : L.obj 0} (h : d.saturation.has t) :
    ∃ y : K.obj 0, ∃ z : L.obj 1, atEnd z 0 = t ∧ atEnd z 1 = d.app y := by
  obtain ⟨c,r⟩ := h
  obtain ⟨y,rfl⟩ := K.quotient_onto 0 c
  have e := ((d.quotient_natural y).trans r).symm
  rw [L.quotient_zero,L.quotient_zero] at e
  let p : Map L (discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
  have l : KanFibration p := by
    intro U A B i w a b _
    obtain ⟨s,f⟩ := k i w a
    exact ⟨s,f,Pasting.PartialMap.ext fun _ _ => Subsingleton.elim (α := Unit) _ _⟩
  have j : Components.Path L.edges t (d.app y) := Quotient.exact e
  have m : Rel p t (d.app y) := j.map id (by
    rintro _ _ ⟨u,rfl,rfl⟩
    exact ⟨u,rfl,rfl,(),rfl⟩)
  obtain ⟨z,a,b,_⟩ := Rel.compress l m
  exact ⟨y,z,a,b⟩

def Accepts (s : Transform X T) : Prop :=
  ∀ a : A.Idx, (T.act (B.arrow a.1)).saturation.has ((s.val _).app a.2.val)

theorem restriction (q : Transform A.attach T) : A.Accepts (A.inclusion.thenMap q) := by
  intro a
  have h := A.restrict_valid q.plain a
  exact congrArg (q.val _).app (congrArg A.base ((X.obj _).constant_zero a.2.val)) ▸ h

theorem extensions (k : ∀ i, KanObject (T.obj (B.upper i))) (s : Transform X T)
    (h : A.Accepts s) : ∃ q : Transform A.attach T, A.inclusion.thenMap q = s := by
  let y := fun a => (path (k _) (h a)).choose
  let z := fun a => (path (k _) (h a)).choose_spec.choose
  have t (a) : atEnd (z a) 0 = (s.val _).app a.2.val ∧
      atEnd (z a) 1 = (T.act (B.arrow a.1)).app (y a) :=
    (path (k _) (h a)).choose_spec.choose_spec
  let w : A.Data (simplex 0) T :=
    { old := s.plain
      path := fun a => ⟨fun b => (T.obj _).act b.2 (z a),
        fun u b => ((T.obj _).comp u b.2 _).symm⟩
      endMap := fun a => ⟨fun _ => (T.obj _).constant (y a) _,
        fun u _ => ((T.obj _).constant_natural _ u).symm⟩
      start := fun a {n} _ => ((T.obj _).comp (Arrow.drop n) (const 0 0) (z a)).symm.trans
        ((congrArg ((T.obj _).act (Arrow.drop n)) (t a).1).trans
          ((s.val _).natural _ _).symm)
      finish := fun a {n} _ => ((T.obj _).comp (Arrow.drop n) (const 1 0) (z a)).symm.trans
        ((congrArg ((T.obj _).act (Arrow.drop n)) (t a).2).trans
          ((T.act _).natural _ _).symm) }
  exact ⟨Transform.forget w.assemble,rfl⟩

end Marks
end WeakUnits.Theta
