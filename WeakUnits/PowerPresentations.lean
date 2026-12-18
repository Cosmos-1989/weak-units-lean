module
public import WeakUnits.ProductDiagrams

@[expose] public section

/-! # Simultaneous markings, the zero-dimensional comparison and singleton products -/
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

include h in
theorem valid_product (d : ∀ i, CompleteSegal (Y i)) :
    ((productMarks A).valid (fullProd Y)).has (productMap p).plain := by
  intro j t a
  exact (pack Y (site n)).marked (fun i => Boundary.good (d i).fibrant (site n))
    (fun i => (d i).complete) j _ (fun i => h i j (t i) (a i))

def succeeds {Q : Space (site n)} {X : Pre (theta n)}
    (B : Marking (globes n) Q) (b : Mor Q (restrict (site n) X)) :=
  ∃ v : (B.valid X).has b.plain, Presents B b v

def stable (A : ∀ i, Marking (globes n) (E i)) (p : ∀ i, Mor (E i) (restrict (site n) (Y i))) :=
  ∀ (J : Type) (a : J → I),
    succeeds (productMarks (fun j => A (a j))) (productMap (fun j => p (a j)))

theorem zero {E : I → Space (site 0)} {Y : I → Pre (theta 0)}
    (A : ∀ i, Marking (globes 0) (E i)) (p : ∀ i, Mor (E i) (restrict (site 0) (Y i)))
    (u : ∀ i, (p i).Weak) (k : ∀ i x, KanObject ((E i).obj x))
    (l : ∀ i x, KanObject ((Y i).obj x)) : stable A p := by
  intro J a
  exact ⟨_,Realization.zero (fun x => Pasting.Families.equiv (fun j => u (a j) x)
    (fun j => k (a j) x) (fun j => l (a j) x)) _⟩

variable {P : Space (site n)} {X : Pre (theta n)} (B : Marking (globes n) P)
    (T : Pre (theta n))

def singleton (X : Pre C) : Transform X (fullProd (fun _ : Unit => X)) :=
  ⟨fun _ => ⟨fun t _ => t,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def sole : SimpIso ((productMarks (fun _ : Unit => B)).valid T).toSimp (B.valid T).toSimp where
  to :=
    { app := fun t => ⟨⟨fun x => ⟨fun z => (t.val.val x).app (fun _ => z.1,z.2),
        fun u z => (t.val.val x).natural u (fun _ => z.1,z.2)⟩,
        fun f h z => t.val.natural f h (fun _ => z.1,z.2)⟩,
        fun j v a => t.property j (fun _ => v) (fun _ => a)⟩
      natural := fun _ _ => rfl }
  inv := ⟨fun t => ⟨((proj (fun _ : Unit => P) ()).into _).app t.val,
    fun j v a => t.property j (v ()) (a ())⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

theorem once (s : stable A p) (i : I) : succeeds (A i) (p i) := by
  obtain ⟨v,g⟩ := s Unit (fun _ => i)
  have z : ((A i).valid (Y i)).has (p i).plain := by
    intro j t a
    let f := project (fun _ : Unit => Y i) ()
    exact Boundary.Marked.post f j (v j (fun _ => t) (fun _ => a))
  refine ⟨z,fun T k => ?_⟩
  let e := project (fun _ : Unit => Y i) ()
  have a : HEquiv (e.into T) :=
    ⟨(singleton (Y i)).into T,.refl _,.refl _⟩
  exact (a.comp (g T k)).comp (HEquiv.of_iso (sole (A i) T))

theorem disjoint (s : ∀ i, succeeds (A i) (p i)) :
    succeeds (marks A) (sumMap p) :=
  ⟨_,presents_sum A p (fun i => (s i).choose) (fun i => (s i).choose_spec)⟩
end
end Assembly

end Positive
end WeakUnits.Theta
