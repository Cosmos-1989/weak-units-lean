module
public import WeakUnits.CompletedRealization

@[expose] public section

/-! # Adjoints after complete Segal replacement, with relative uniqueness -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section
variable {X Y T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}

open Pasting.Arc (atEnd lift_ends constant)
variable (A)

def Fixed (p q : Transform (realize A) X) :=
  ∃ u : ((realize A).maps X).obj 1, atEnd u 0 = p.plain ∧ atEnd u 1 = q.plain ∧
    (project A X).app u = (A.valid X).toSimp.constant ((project A X).app p.plain) 1

theorem unique (k : CompleteSegal X) {p q : Transform (realize A) X}
    (e : (insert A).seq (arrow (site n) p) = (insert A).seq (arrow (site n) q)) :
    Fixed A p q := by
  let a (i : Fin 2) := if i = 0 then p.plain else q.plain
  let z := (project A X).app p.plain
  have h : ∀ i, (project A X).app (a i) = atEnd ((A.valid X).toSimp.constant z 1) i := by
    intro i
    rw [constant]
    unfold a
    split
    · rfl
    exact Subtype.ext (congrArg Mor.plain e.symm)
  obtain ⟨u,t,g⟩ := lift_ends (lifting A k) a _ h
  exact ⟨u,t 0,t 1,g⟩

theorem extend (k : CompleteSegal X) (q : Transform (object A) X) :
    ∃ p : Transform (realize A) X, (Completion.unit (object A)).thenMap p = q := by
  obtain ⟨d⟩ := Pasting.TrivialFibration.contracts (Completion.universal (object A) k)
  exact ⟨Transform.forget (d.sectionMap.app q.plain),congrArg Transform.forget (d.right q.plain)⟩

theorem adjoints (k : CompleteSegal X) (a : Mor P (restrict (site n) X)) :
    (∃ p : Transform (realize A) X, (insert A).seq (arrow (site n) p) = a) ↔
      (A.valid X).has a.plain := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ((project A X).app p.plain).property
  intro h
  obtain ⟨d⟩ := Pasting.TrivialFibration.contracts (lifting A k)
  exact ⟨Transform.forget (d.sectionMap.app ⟨a.plain,h⟩),
    congrArg Mor.forget (congrArg Subtype.val (d.right ⟨a.plain,h⟩))⟩

theorem pointwise_iff (k : CompleteSegal X) {a : Mor P (restrict (site n) X)}
    (h : (A.valid X).has a.plain) {p : Transform (realize A) X}
    (e : (insert A).seq (arrow (site n) p) = a) :
    Pointwise p ↔ Presents A a h := by
  have b : (label A).seq (arrow (site n) ((Completion.unit (object A)).thenMap p)) = a := e
  rw [← adjoint_iff A a h b]
  exact ⟨fun w => (Completion.equivalence _).comp w.local,
    fun w => (Local.cancel_left (Completion.equivalence _) w).pointwise (complete _) k⟩

theorem rectangular (k : CompleteSegal T) :
    TrivialFibration (project A T) ∧ HEquiv (Disks.comparison A T) ∧
      HEquiv ((project A T).thenMap (Disks.comparison A T)) := by
  have t := Disks.marked_rect A _ k.fibrant
  exact ⟨lifting A k,t,(HEquiv.of_trivial (lifting A k)).comp t⟩
end
end Realization
end Positive
end WeakUnits.Theta
