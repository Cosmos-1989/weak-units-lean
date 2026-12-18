module
public import WeakUnits.MarkedLift
public import WeakUnits.ComponentRestriction

@[expose] public section

/-! # Pulling markings back along pointwise covers -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Marking
variable {B : Collapses C} {A : Marking B P} {D : Marking B Q}

def pull (D : Marking B Q) (f : Mor P Q) : Marking B P :=
  ⟨fun i v => D.has i ((f.val _).app v)⟩

def projection (D : Marking B Q) (f : Mor P Q) : Hom (D.pull f) D :=
  ⟨f,fun _ _ e => e⟩

namespace Hom
variable (a : Hom A D)

def Covers := ∀ i v, D.has i v → ∃ u, A.has i u ∧ (a.map.val _).app u = v

theorem reflects (c : a.Covers) (s : (Q.maps (restrict W T)).obj n) :
    (A.valid T).has ((a.map.into _).app s) ↔ (D.valid T).has s := by
  refine ⟨?_,fun h => ((a.pre T).app ⟨s,h⟩).property⟩
  intro h i v l
  obtain ⟨u,d,rfl⟩ := c i v l
  exact (congrArg (T.act (B.arrow i)).saturation.has (congrArg
    (fun z => (s.val (B.upper i)).app (z,Arrow.ident n))
      ((a.map.val (B.upper i)).natural (Arrow.drop n) u))).mp (h i u d)

theorem equiv (c : a.Covers) (w : a.map.Weak) (k : Fibrant (restrict W T)) :
    HEquiv (a.pre T) :=
  Pasting.ComponentsOf.equiv (Mor.into_equiv w (Fibrant.strong k))
    (fun e => D.components e) (fun e => A.components e) (fun s => a.reflects c s)

end Hom

theorem covers (D : Marking B Q) (f : Mor P Q) (w : ∀ x, TrivialFibration (f.val x)) :
    (D.projection f).Covers := by
  intro i v h
  obtain ⟨d⟩ := Pasting.TrivialFibration.contracts (w (B.upper i))
  exact ⟨d.sectionMap.app v,(congrArg (D.has i) (d.right v)).mpr h,d.right v⟩

end Marking

end Positive
end WeakUnits.Theta
