module
public import WeakUnits.BinaryRealization

@[expose] public section

/-! # Realization of the domain of binary composition -/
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

open Realization (Local Pointwise)
variable {Q : Space (site n)} {X T : Pre (theta n)} {D : Marking (globes n) Q}
  {b : Mor Q (restrict (site n) X)}

theorem succeeds.post (s : succeeds D b) {f : Transform X T} (e : Local f) :
    succeeds D (b.seq (arrow (site n) f)) := by
  obtain ⟨v,g⟩ := s
  exact ⟨((D.post f).app ⟨b.plain,v⟩).property,fun R k => (e R k).comp (g R k)⟩

theorem succeeds.cover {P : Space (site n)} {M : Marking (globes n) P}
    (a : Marking.Hom M D) (c : a.Covers) (w : a.map.Weak) (s : succeeds M (a.map.seq b)) :
    succeeds D b := by
  obtain ⟨v,g⟩ := s
  have d := (a.reflects c b.plain).mp v
  exact ⟨d,(Realization.cover_test a b d c w).mp g⟩

def both (i j : I) : Bool → I
  | false => i
  | true => j

theorem binary (s : RealizedFamily A p) (i j : I) :
    Realized (pairMarks (A i) (A j)) ((p i).prod (p j)) (X := (Y i).prod (Y j)) := by
  let l := both i j
  let q := twoProjection (fun b => E (l b)) (fun b => A (l b))
  let f := (project (fun b => Y (l b)) false).pair (project (fun b => Y (l b)) true)
  have w : Pointwise f := fun x => HEquiv.of_iso (twoIso (fun b => (Y (l b)).obj x))
  have v := s.2 Bool l
  have u := (realized_iff _ _ v.1).mp v
  apply (realized_iff _ _ (binary_complete (s.1 i).1 (s.1 j).1)).mpr
  exact succeeds.cover q (two_covers _ _) (two_weak _ _) (u.post w.local)
end
end Assembly

end Positive
end WeakUnits.Theta
