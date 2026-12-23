module
public import WeakUnits.RelativeExcision
public import WeakUnits.PathPullback

@[expose] public section

/-! # Isomorphism of the solution spaces for an attachment with separated occurrences -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

variable {Q : SetPre C} {E : Part Q}
namespace PairMap
variable (f : PairMap B E)

def project (d : Problem E T U) : Map d.solutions (f.pull d).solutions where
  app s := ⟨s.val.thenMap (f.all.back T),fun t v =>
    ⟨fun h => congrArg (f.all.back T).app ((s.property t v).1 h),
      congrArg (f.back T).app (s.property t v).2⟩⟩
  natural _ _ := rfl

namespace Excision
variable {f} (h : Excision f) (d : Problem E T U)
include h

theorem dataAt (s : (f.pull d).solutions.obj n) (t : K.obj m) (v : Arrow m n) :
    ∃ u : (space (full Q) T).obj m, (select T (top E)).app u = d.base.val t trivial ∧
      (f.all.back T).app u = s.val.app (t,v) :=
  h.descend _ _ (s.property t v).2

noncomputable def restore : Map (f.pull d).solutions d.solutions where
  app s := ⟨{
    app := fun z => (h.dataAt d s z.1 z.2).choose
    natural := by
      rintro m n u ⟨t,v⟩
      have a := (h.dataAt d s t v).choose_spec
      have b := (h.dataAt d s (K.act u t) (u.comp v)).choose_spec
      exact h.ext (b.1.trans ((d.base.natural u t trivial).trans
        (congrArg ((space E T).act u) a.1.symm))) (b.2.trans
          ((s.val.natural u (t,v)).trans (congrArg ((space (full P) T).act u) a.2.symm))) },
    fun t v => ⟨fun k => h.ext
      ((h.dataAt d s t v).choose_spec.1.trans (Pasting.val_eq d.agree t k).symm)
      ((h.dataAt d s t v).choose_spec.2.trans ((s.property t v).1 k)),
      (h.dataAt d s t v).choose_spec.1⟩⟩
  natural _ _ := rfl

noncomputable def iso : Pasting.SimpIso d.solutions (f.pull d).solutions where
  to := f.project d
  inv := h.restore d
  left := by
    intro n s
    apply Subtype.ext
    apply Map.ext
    rintro m ⟨t,v⟩
    have a := (h.dataAt d ((f.project d).app s) t v).choose_spec
    exact h.ext (a.1.trans (s.property t v).2.symm) a.2
  right := fun s => Subtype.ext (Map.ext fun z => (h.dataAt d s z.1 z.2).choose_spec.2)

open Pasting.Fillers (Acyclic)
theorem paths (e : Fin 2 → (space (full Q) T).obj 0) (g : (space E T).obj 1)
    (u : ∀ j, (select T (top E)).app (e j) = Pasting.Arc.atEnd g j)
    (c : Acyclic (Indexed.Extensions (select T (top B)) (f.endpoints e) (f.oldPath g))) :
    Acyclic (Indexed.Extensions (select T (top E)) e g) := by
  rw [← pull_paths _ _ _ u] at c
  let F := h.iso (Interval.problem e g u)
  intro L W
  exact Acyclic.retract c F.to F.inv F.left W

end Excision

end PairMap

end WeakUnits.Theta.Attachment
