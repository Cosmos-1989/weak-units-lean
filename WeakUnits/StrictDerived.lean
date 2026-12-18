module
public import WeakUnits.StrictRightAdjunction

@[expose] public section

/-! # Comparison of the ordinary and coherent right extensions over a fibrant diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

namespace Strict
open Probes (idAt single)
open Pasting (SimpIso HEquiv KanObject KanFibration TrivialFibration)
variable (F : Index V W) (Y : Space V)

variable {F Y}
theorem projection (r : ((probe F x).maps Y).obj n) :
    restrictTo (P := (rep W x).tensor (simplex n)) ((single x (obj F Y)).inv.app r) = r := by
  apply Mor.ext
  rintro d m ⟨⟨⟨⟩,f,h⟩,u⟩
  exact congrArg (fun z : address F x d => (r.val d).app (m := m) (z,u))
    (Sigma.ext rfl (heq_of_eq (Subtype.ext (C.left _))))

def compare (F : Index V W) (Y : Space V) : Mor (obj F Y) (extend F Y) :=
  (unit F (obj F Y)).seq (map F (counit F Y))

theorem mate {a : Mor (P.pull F) Y} (g : (Q.maps P).obj n) :
    (forward F Q Y).app (g.seq ((unit F P).seq (map F a))) =
      (asDerived (Q.pull F) Y).app ((g.pull F).seq a) := by
  have u := natural_target F Q a (g.seq (unit F P))
  refine u.trans ?_
  change (into (Q.pull F) a).induce.app ((coherent F Q P).app g) = _
  rw [factors]
  refine Eq.trans (natural_target (identical V) (Q.pull F) a
    ((g.pull F).seq (unit (identical V) (P.pull F)))).symm ?_
  exact congrArg (fun b => (forward (identical V) (Q.pull F) Y).app ((g.pull F).seq b))
    (unit_natural (identical V) a)

theorem formula :
    ((compare F Y).val x).thenMap
      ((single x (extend F Y)).symm.seq (adjunction F (rep W x) Y)).to =
        asDerived (probe F x) Y := by
  apply Map.ext
  intro n r
  let e := (single x (obj F Y)).inv.app r
  have v : (single x (extend F Y)).inv.app (((compare F Y).val x).app r) =
      e.seq (compare F Y) := by
    apply (single x (extend F Y)).one n
    exact ((single x (extend F Y)).right _).trans
      (congrArg ((compare F Y).val x).app ((single x (obj F Y)).right r)).symm
  refine (congrArg (forward F (rep W x) Y).app v).trans ((mate e).trans ?_)
  exact congrArg (asDerived (probe F x) Y).app (projection r)

theorem weak (h : Fibrant Y) : Mor.Weak (compare F Y) := by
  intro x
  apply HEquiv.cancel_right (HEquiv.of_iso ((single x (extend F Y)).symm.seq
    (adjunction F (rep W x) Y)))
  rw [formula]
  exact inclusion _ h (Probes.object_kan h)

end Strict

end Ran
end Positive
end WeakUnits.Theta
