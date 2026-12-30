module
public import WeakUnits.PuncturedCoherentCones

@[expose] public section

/-! # The induced map of homotopy colimits passes the Segal lifting test -/
namespace WeakUnits.Theta.Presentation
open Site CutMaps CutMaps.Nerve Descent
open Pasting (Simp Arrow)
noncomputable section
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S) {m n k : Nat} {x y z : C.Obj}
open Bar
open Theta.Attachment (cut)
open Pasting (TrivialFibration SimpIso)
variable (B : Part X) {i j : I.Obj} {T : Pre C}

open Positive.Entire.Segal (onFull on_part)

def allFrames : Transform (D.fullBar H) (D.sliced H (full X)) :=
  ⟨fun _ => ⟨fun p => ⟨p,trivial⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def forgetFull : Transform (D.sliced H (full X)) (D.fullBar H) :=
  ⟨fun _ => ⟨Subtype.val,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def allMaps (T : Pre C) :
    SimpIso ((D.fullBar H).maps T) ((D.sliced H (full X)).maps T) where
  to := (D.forgetFull H).into T
  inv := (D.allFrames H).into T
  left _ := rfl
  right _ := rfl

def components (T : Pre C) :
    Bar.Diagram.NatMap (D.coeff H (full X) T) (D.coeff H A T) where
  val p := (onFull (yo (D.src p)) T).inv.thenMap ((cut A (D.label p)).embed.const.into T)
  natural _ _ := rfl

theorem restrict_map (T : Pre C) :
    (D.includeBar H).into T = (((D.allMaps H T).to.thenMap
      (D.comparison H (full X) T).to).thenMap (D.components H T).onLimit).thenMap
        (D.comparison H A T).inv := by
  apply Pasting.Map.ext
  intro n a
  exact (D.write_read H A (((D.includeBar H).into T).app a)).symm

variable (l : SegalFibrant S T)
include l

theorem on_piece (i : I.Obj) :
    TrivialFibration ((D.components H T).val i) := by
  refine TrivialFibration.seq (onFull (yo (D.src i)) T).symm.trivial ?_
  apply (on_part (cut A (D.label i)) T).mpr
  rw [D.proper_cut i]
  exact l.proper _ (D.nonglobe i)

theorem on_bar : TrivialFibration ((D.includeBar H).into T) := by
  rw [D.restrict_map H]
  exact TrivialFibration.seq (TrivialFibration.seq
    (TrivialFibration.seq (D.allMaps H _).trivial (D.comparison H _ _).trivial)
      ((D.components H _).trivial (D.on_piece H l))) (D.comparison H _ _).symm.trivial

include H in
theorem on_relative : TrivialFibration (D.base.into T) :=
  (D.pushout H).enriched (D.on_bar H l)

end
end WeakUnits.Theta.Presentation
