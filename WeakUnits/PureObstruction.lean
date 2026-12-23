module
public import WeakUnits.SubstitutionObstruction

@[expose] public section

/-! # The obstruction and the loop test on the nerve of proper pure presentations -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

open Bar Bar.Diagram.Base
open Pasting (Homotopic)
open Pasting.Fillers (Acyclic basepoint terminate)
namespace Step
variable (A : Step p) {Y : Pre (siteCat n)} {K : Simp} {U : Pasting.Sub K}
    (d : Problem A.smaller Y U) (k : SegalFibrant (system n) Y)

include k

theorem choices : Acyclic (A.stage.family d).limit := Stage.cone_acyclic A.proper k d

theorem independent (s t : (A.stage.family d).limit.obj 0) :
    Homotopic (A.atNerve d s) (A.atNerve d t) := by
  have h := congrArg (A.stage.based d).projMap.onLimit.components
    (unique_component (A.choices d k) s t)
  exact (map_path h).pre _

theorem extends_iff (s : (A.stage.family d).limit.obj 0) :
    Nonempty (d.solutions.obj 0) ↔ ∃ z, Homotopic (A.atNerve d s)
      ((terminate _).thenMap (basepoint z)) := by
  rw [Stage.obstruction_iff A.proper k s]
  exact ⟨fun ⟨z,h⟩ => ⟨z,h.pre (induced A.encode)⟩,
    fun ⟨z,h⟩ => ⟨z,h.pre (induced A.decode)⟩⟩

theorem contractible (h : Contracts (Term.presentations p)) : Acyclic d.solutions :=
  Stage.contractible_index A.proper k d (A.contracts h)

variable {i : (Term.presentations p).Obj} (h : Obstruction.Connected (Term.presentations p).Hom i)
include h

theorem zero_type (z : Pasting.Truncated (A.stage.target d)) : Acyclic d.solutions :=
  Stage.zero_type A.proper k (A.connected h) z

theorem one_type (z : OneType (A.stage.target d)) (r : Nonempty (d.solutions.obj 0)) :
    Acyclic d.solutions :=
  Stage.one_type A.proper k (A.connected h) z r

theorem loops (z : OneType (A.stage.target d)) (s : (A.stage.family d).limit.obj 0)
    (v : (nerve (Term.presentations p)).obj 0) :
    Acyclic d.solutions ↔ NullLoops (A.atNerve d s) v := by
  have e := (null_iff (asCone (A.atNerve d s))).symm.trans
    (loop_test h (A.stage.target_kan d k.injective) z _ v)
  exact Iff.trans ⟨Acyclic.point,A.one_type d k h z⟩ ((A.extends_iff d k s).trans e)

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
