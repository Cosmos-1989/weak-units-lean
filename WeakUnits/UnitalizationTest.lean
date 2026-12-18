module
public import WeakUnits.UnitRecognition
public import WeakUnits.PaddedEquivalence

@[expose] public section

/-! # A mapping-space criterion for the unitalization of a semi-simplicial theta space -/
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

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

theorem injective (k : ∀ x, KanObject (P.obj x)) : InjectiveFibrant (model A) :=
  Entire.to_full (T := model A) (fibrant A k)

def endpoints := ∀ u v : (P.obj (susp C.pt)).obj 0, (A.sub ()).has u → (A.sub ()).has v →
  (P.obj (pt C)).cls ((P.act (Strings.source C.pt)
    ⟨Increasing.of_hits fun i => Fin.elim0 i,fun _ _ _ => trivial⟩).app u) =
  (P.obj (pt C)).cls ((P.act (Strings.source C.pt)
    ⟨Increasing.of_hits fun i => Fin.elim0 i,fun _ _ _ => trivial⟩).app v) →
    (P.obj _).cls u = (P.obj _).cls v

theorem unique (l : endpoints A) : Unique A := by
  rintro ⟨⟩
  exact ⟨Strings.source C.pt,⟨Increasing.of_hits fun i => Fin.elim0 i,fun _ _ _ => trivial⟩,
    ((wreath C).unique _).trans ((wreath C).unique _).symm,l⟩

theorem comparison (k : Fibrant P) (u : ∀ x, KanObject (P.obj x))
    (r : Recovered A) (q : endpoints A) :
    ∃ p : Mor P (source A), p.Weak ∧
      Marking.Matches (marking A) (marks (outer C) (disk C) (model A)) p :=
  Extension.realize A k u r (unique A q) ((forms C).restrict_fibrant (injective A u))

variable {P : Space (outer (theta n))} {A : Marks (disk (theta n)) P}
    {p : Mor P (source A)} (c : Marking.Matches (marking A)
      (marks (outer (theta n)) (disk (theta n)) (model A)) p)

def test (T : Pre (theta (n+1))) :
    Map ((model A).maps T) ((marking A).valid T).toSimp :=
  (restrictMarked (outer (theta n)) _ (model A) T).thenMap (c.pre T)

theorem universal (w : p.Weak) (T : Pre (theta (n+1))) (h : Outer.CompleteSegal T) :
    HEquiv (test c T) :=
  (Repetition.outer_unitality h (model A)).comp
    (c.equiv w ((forms (theta n)).restrict_fibrant h.fibrant.injective))

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
