module
public import WeakUnits.FiniteTowerRecursion

@[expose] public section

/-! # The marking criterion for a map of towers -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {A : Layer S} {A' : Layer T} {h : d < w} {f : FaceMap S T}
open Labels (FamilyOf ClassOf atoms down Correct)
open Disks (globes)
namespace Tower
open Labels.Arrays (UnitMarking Admits WeakAt LayerTest IsIdentity)
open Rect.Prolong.Tables (ProductCompatible)
variable {U : Tower w A.next n} {V : Tower w A'.next n}
    {p : Step f A A'} {q : Strict p.next U V}

def UnitAt (r : Recursive (Tower.step h A U)) {a : B} {x : A.X a}
    (t : Cells.Hom (atoms U.system) x x) : Prop :=
  WeakAt (U := (Tower.step h A U).marks) (h := h) (N := U.system) (r.admits.closed a) t

theorem marked_bead {a : B} {x : A.X a} (v : Cells.Hom (atoms U.system) x x) :
    ((Tower.step h A U).marks a).has (0 : Fin (n+1))
      (String.bead (N := U.system) (x := (theta n).pt) v) ↔
    Acts (atoms U.system) ⟨d,h⟩ rfl (ClassOf U.marks) v := by
  constructor
  · rintro ⟨y,t,e,g⟩
    obtain rfl : y = x := congrArg (fun u : String U.system a (susp (theta n).pt) =>
      u.node 0 (Nat.zero_le _)) g
    have w : t = v := eq_of_heq (Sigma.mk.inj
      (congrArg (String.readBead U.system (theta n).pt) g)).2
    exact w ▸ e
  exact fun e => ⟨x,v,e,rfl⟩

theorem unit_bead (r : Recursive (Tower.step h A U)) {a : B} {x : A.X a}
    (t : Cells.Hom (atoms U.system) x x) :
    UnitAt r t ↔ ((Tower.step h A U).marks a).has (0 : Fin (n+1))
      (String.bead (N := U.system) (x := (theta n).pt) t) :=
  (r.weak t).trans (marked_bead t).symm

namespace Strict

def Keeps (r : Recursive (Tower.step h A U)) (s : Recursive (Tower.step h A' V))
    (p : Step f A A') (q : Strict p.next U V) :=
  ∀ a (x : A.X a) (t : Cells.Hom (atoms U.system) x x),
    UnitAt r t → UnitAt s (x := p.val _ x) ((q.onNerve.atShape (theta n).pt).val _ t)

theorem marked_iff (r : Recursive (Tower.step h A U)) (s : Recursive (Tower.step h A' V)) :
    Marked (Strict.step (h := h) p q) ↔ Keeps r s p q ∧ Marked q := by
  constructor
  · intro e
    refine ⟨?_,Labels.next (n := n) (m := q.onNerve) (h := h)
      (D := (Tower.step h A U).marks) (D' := (Tower.step h A' V).marks) e⟩
    intro a x t u
    apply (unit_bead s _).mpr
    have g := e a (0 : Fin (n+1)) _ ((unit_bead r t).mp u)
    have b := String.bead_map (p := p) (x := (theta n).pt) q.onNerve t
    exact (congrArg (((Tower.step h A' V).marks (f.map a)).has (0 : Fin (n+1))) b).mp g
  rintro ⟨l,k⟩ a i
  refine Fin.cases ?_ (fun j => ?_) i
  · rintro _ ⟨x,t,e,rfl⟩
    exact ⟨_,_,(s.weak _).mp (l a x t ((r.weak t).mpr e)),
      (String.bead_map (x := (theta n).pt) q.onNerve t).symm⟩
  intro z
  obtain ⟨x,y,t,rfl⟩ := String.as_bead (N := U.system) (x := (globes n).upper j) z
  intro e
  have b := String.bead_map (p := p) (x := (globes n).upper j) q.onNerve t
  exact (congrArg (((Tower.step h A' V).marks (f.map a)).has j.succ) b.symm).mp (k _ j t e)

end Strict
end Tower
end Native
end
end WeakUnits.Cells
