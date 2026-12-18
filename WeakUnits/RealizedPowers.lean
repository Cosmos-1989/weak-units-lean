module
public import WeakUnits.PowerPresentations
public import WeakUnits.RealizationAdjunction

@[expose] public section

/-! # Simultaneous realizations of a family and its indexed products -/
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

open Disks (globes)
open Outer (CompleteSegal)
open Realization (Presents test)
variable {E : I → Space (site n)} {Y : I → Pre (theta n)}
    (A : ∀ i, Marking (globes n) (E i)) (p : ∀ i, Mor (E i) (restrict (site n) (Y i)))
    (h : ∀ i, ((A i).valid (Y i)).has (p i).plain)

open Realization (realize insert Pointwise Fixed)
variable {Q : Space (site n)} {X : Pre (theta n)}
    (D : Marking (globes n) Q) (b : Mor Q (restrict (site n) X))

def Realized :=
  CompleteSegal X ∧
    ∃ f : Transform (realize D) X, Pointwise f ∧ (insert D).seq (arrow (site n) f) = b ∧
      ∀ g : Transform (realize D) X, (insert D).seq (arrow (site n) g) = b → Fixed D g f

theorem realized_iff (k : CompleteSegal X) : Realized D b ↔ succeeds D b := by
  constructor
  · rintro ⟨_,f,w,e,_⟩
    have a := (Realization.adjoints D k b).mp ⟨f,e⟩
    exact ⟨a,(Realization.pointwise_iff D k a e).mp w⟩
  rintro ⟨m,u⟩
  obtain ⟨f,e⟩ := (Realization.adjoints D k b).mpr m
  exact ⟨k,f,(Realization.pointwise_iff D k m e).mpr u,e,
    fun _ r => Realization.unique D k (r.trans e.symm)⟩

def RealizedFamily :=
  (∀ i, Realized (A i) (p i)) ∧
  ∀ (J : Type) (a : J → I),
    Realized (productMarks (fun j => A (a j))) (productMap (fun j => p (a j)))

theorem realizes (s : stable A p) (k : ∀ i, CompleteSegal (Y i)) : RealizedFamily A p :=
  ⟨fun i => (realized_iff _ _ (k i)).mpr (once A p s i),
   fun J a => (realized_iff _ _ (complete (fun j => k (a j)))).mpr (s J a)⟩
end
end Assembly

end Positive
end WeakUnits.Theta
