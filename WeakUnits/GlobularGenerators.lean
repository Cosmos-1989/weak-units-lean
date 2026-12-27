module
public import WeakUnits.FoldedSummands
public import WeakUnits.SplitRepresentables
public import WeakUnits.PulledGenerators

@[expose] public section

/-! # Monomorphic tests for constancy of the zero row -/

namespace WeakUnits.Theta.Positive.Rect
open Site SmallObject Entire
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
open Prolong.Full (rows Regular)
open Prolong (Segal graph read)
noncomputable section
variable {C : Cat} {a b m n : Nat} {Y : Pre (delta C)}
namespace Tests

open Entire.Saturation (rep)
open Prolong.Fixed (Globular constant)
variable {x y : C.Obj} {r : C.hom x y} {d : C.hom y x} {T : Pre C}

theorem split_test (e : C.mul r d = C.unit x) (k : InjectiveFibrant T) :
    TrivialFibration ((rep r).into T) ↔ HEquiv (T.act d) := by
  have both : HEquiv ((T.act d).thenMap (T.act r)) := by
    have a : (T.act d).thenMap (T.act r) = Pasting.identity _ :=
      Map.ext fun t => Entire.Saturation.retract e T t
    rw [a]
    exact ⟨Pasting.identity _,.refl _,.refl _⟩
  rw [Pasting.KanFibration.trivial_iff (Entire.kan (Entire.Saturation.mono e) k)]
  have h := HEquiv.of_iso (yoneda y T)
  have l := HEquiv.of_iso (yoneda x T)
  constructor
  · intro w
    have v := w.comp l
    change HEquiv (((rep r).into T).thenMap (evaluate x T)) at v
    rw [Entire.Saturation.compat] at v
    exact HEquiv.cancel_right (HEquiv.cancel_left h v) both
  intro w
  apply HEquiv.cancel_right l
  change HEquiv (((rep r).into T).thenMap (evaluate x T))
  rw [Entire.Saturation.compat]
  exact h.comp (HEquiv.cancel_left w both)

variable {U : Pre (product (n+1))}

def origin (t : (product n).Obj) :
    (delta (product n)).hom (0,(product n).pt) (0,t) :=
  (Arrow.ident _, Multi.firstGrid n t)

def collapse (t : (product n).Obj) :
    (delta (product n)).hom (0,t) (0,(product n).pt) :=
  (Arrow.ident _, (product n).last t)

theorem section_origin (t : (product n).Obj) :
    (delta (product n)).mul (origin t) (collapse t) =
      (delta (product n)).unit (0,(product n).pt) :=
  Prod.ext rfl (((product n).unique _).trans ((product n).unique _).symm)

def globular (t : (product n).Obj) := Frame.generator (rep (origin t))

theorem globular_valid (k : InjectiveFibrant U) (l : Globular (rows (C := product n) U))
    (t : (product n).Obj) (m : Nat) : TrivialFibration ((globular t m).inc.into U) :=
  Frame.valid _ (Entire.Saturation.mono (section_origin t)) k
    ((split_test (section_origin t) k).mpr (l t)) m

theorem globular_criterion (k : InjectiveFibrant U)
    (l : ∀ (t : (product n).Obj) m, Extends (globular t m).inc U) :
    Globular (rows (C := product n) U) :=
  fun t => (split_test (section_origin t) k).mp
    (Frame.criterion _ (Entire.Saturation.mono (section_origin t)) (l t))

end Tests
end
end WeakUnits.Theta.Positive.Rect
