module
public import WeakUnits.BinaryPresentation

@[expose] public section

/-! # Transport of product presentations along pointwise equivalences of complete targets -/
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

open Realization (Pointwise Local insert realize)
open Disks (globes)
open Outer (CompleteSegal)
variable {E : I → Space (site n)} {Y Z : I → Pre (theta n)}
  (A : ∀ i, Marking (globes n) (E i))
  (p : ∀ i, Mor (E i) (restrict (site n) (Y i)))
  (f : ∀ i, Transform (Y i) (Z i))

def parallel : Transform (fullProd Y) (fullProd Z) :=
  gather (fun i => (project Y i).thenMap (f i))

theorem parallel_equiv (k : ∀ i, CompleteSegal (Y i)) (l : ∀ i, CompleteSegal (Z i))
    (w : ∀ i, Pointwise (f i)) : Pointwise (parallel f) :=
  fun t => Pasting.Families.equiv (fun i => w i t)
    (fun i => object_kan (k i).fibrant.injective t) (fun i => object_kan (l i).fibrant.injective t)

theorem succeeds.cancel {V : Space (site n)} {D : Marking (globes n) V}
    {X T : Pre (theta n)} {a : Mor V (restrict (site n) X)} {b : Transform X T}
    (v : (D.valid X).has a.plain) (h : Local b)
    (s : succeeds D (a.seq (arrow (site n) b))) : succeeds D a :=
  ⟨v,fun U k => HEquiv.cancel_left (h U k) (s.choose_spec U k)⟩

theorem stable_transport (k : ∀ i, CompleteSegal (Y i)) (l : ∀ i, CompleteSegal (Z i))
    (w : ∀ i, Pointwise (f i)) (v : ∀ i, ((A i).valid (Y i)).has (p i).plain) :
    stable A p ↔ stable A (fun i => (p i).seq (arrow (site n) (f i))) := by
  have d (J : Type) (b : J → I) : Local (parallel (fun j => f (b j))) :=
    (parallel_equiv _ (fun j => k (b j)) (fun j => l (b j)) (fun j => w (b j))).local
  constructor
  · exact fun h J b => (h J b).post (d J b)
  intro h J b
  exact succeeds.cancel (valid_product _ _ (fun j => v (b j)) (fun j => k (b j)))
    (d J b) (h J b)

theorem stable_comparison (k : ∀ i, CompleteSegal (Y i))
    (c : ∀ i, Transform (realize (A i)) (Y i)) (e : ∀ i, Pointwise (c i))
    (v : ∀ i, (insert (A i)).seq (arrow (site n) (c i)) = p i) :
    stable A (fun i => insert (A i)) ↔ stable A p := by
  have h := stable_transport A (fun i => insert (A i)) c (fun _ => Realization.complete _)
    k e (fun _ => Realization.marked _)
  rw [funext v] at h
  exact h
end
end Assembly

end Positive
end WeakUnits.Theta
