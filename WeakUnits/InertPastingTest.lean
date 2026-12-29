module
public import WeakUnits.CoreFromDensity
public import WeakUnits.PastingAfterReflection

@[expose] public section

/-! # Testing pasting by the defining derived globe cone on the original positive restriction -/

namespace WeakUnits.Theta.Positive
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {x : C.Obj} {n : Nat}
open PureSite
variable {P Q : Space (arrows n)} {Y : Pre (siteCat n)} {X : Pre (theta n)}

theorem transfer_full {P Q : Space (site n)} (f : Mor P Q) (k : ∀ x, KanObject (P.obj x))
    (l : ∀ x, KanObject (Q.obj x)) (w : f.Weak) :
    Segal P ↔ Segal Q :=
  ⟨fun h x => (Faces.transport (R := levels n) (x := x) f k l w).mp (h x),
    fun h x => (Faces.transport (R := levels n) (x := x) f k l w).mpr (h x)⟩

theorem pasting_test {A B : Pre (theta n)} {f : Transform A B}
    (s : NerveStep.LocalComparison f) (k : InjectiveFibrant X)
    (g : Segal (restrict (site n) X)) : TrivialFibration (f.into X) :=
  (s.mapping X ((full_core_iff k).mpr g)).1

end Globes
end
end WeakUnits.Theta.Positive
