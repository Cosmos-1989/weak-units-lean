module
public import WeakUnits.RealizedPowers
public import WeakUnits.RealizationCover
public import WeakUnits.BinarySpaces

@[expose] public section

/-! # Binary products of realizations and their marking tests -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Assembly
noncomputable section
open Pasting (SimpIso)
open Pasting.Families (pi)
variable {I : Type} {E F : I → Space W} {Y : I → Pre C}
    {B : Collapses C}

open SmallObject
open Outer (CompleteSegal)

theorem binary_extension {Y : Pre C} (f : Transform X Y) (a : Extends f Z) (b : Extends f T) :
    Extends f (Z.prod T) := by
  intro s
  obtain ⟨u,e⟩ := a (s.thenMap (Z.fst T))
  obtain ⟨v,d⟩ := b (s.thenMap (Z.snd T))
  exact ⟨u.pair v,(congrArg (fun w => w.pair (f.thenMap v)) e).trans (congrArg (fun w => (s.thenMap (Z.fst T)).pair w) d)⟩

theorem binary_complete {X Y : Pre (theta n)} (k : CompleteSegal X) (l : CompleteSegal Y) :
    CompleteSegal (X.prod Y) := by
  rw [Realization.Completion.characterization] at k l ⊢
  exact ⟨fun f a b => binary_extension f (k.1 f a b) (l.1 f a b),
    fun i => binary_extension _ (k.2 i) (l.2 i)⟩

def pairMarks {P Q : Space W} (A : Marking B P) (D : Marking B Q) : Marking B (P.prod Q) :=
  ⟨fun i t => A.has i t.1 ∧ D.has i t.2⟩

def splitTwo {H : Bool → Type} (u : H false) (v : H true) : ∀ i, H i
  | false => u
  | true => v

def twoIso (H : Bool → Simp) : SimpIso (pi H) (times (H false) (H true)) where
  to := ⟨fun t => (t false,t true),fun _ _ => rfl⟩
  inv := ⟨fun {m} t => splitTwo (H := fun i => (H i).obj m) t.1 t.2,
    fun _ _ => funext fun i => by cases i <;> rfl⟩
  left _ := funext fun i => by cases i <;> rfl
  right _ := rfl

variable (D : Bool → Space W) (A : ∀ i, Marking B (D i))

def twoProjection : Marking.Hom (productMarks A) (pairMarks (A false) (A true)) :=
  ⟨(proj D false).pair (proj D true),fun _ _ t => ⟨t false,t true⟩⟩

theorem two_covers : (twoProjection D A).Covers := by
  intro i t a
  refine ⟨(twoIso (fun j => (D j).obj (B.upper i))).inv.app t,?_,rfl⟩
  intro j
  cases j
  · exact a.1
  exact a.2

theorem two_weak : (twoProjection D A).map.Weak :=
  fun x => HEquiv.of_iso (twoIso (fun j => (D j).obj x))
end
end Assembly

end Positive
end WeakUnits.Theta
