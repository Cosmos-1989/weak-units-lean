module
public import WeakUnits.ExcisionAdjoin

@[expose] public section

/-! # Pulling the principal stage back to an excisive local pair -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
variable {Q : SetPre C} {E : Part Q}
namespace PairMap.Excision
variable {f : PairMap E B} (h : f.Excision)
variable (S : Stage B) {s : Q.obj S.globe.src} (e : f.map.app s = S.globe.label)

def stage (e : f.map.app s = S.globe.label) : Stage E where
  globe := ⟨_,s,lift_out e S.globe.out⟩
  atomic := h.atomic e S.atomic
  leg i := S.leg ((h.enlarged e).forward.obj i)
  value i := h.lift_principal e S.globe.out _ (S.value ((h.enlarged e).forward.obj i))
  unique i u w := S.unique ((h.enlarged e).forward.obj i) u
    ((f.map.natural _ _).symm.trans ((congrArg f.map.app w).trans e))

def indices (e : f.map.app s = S.globe.label) :
    Ordinary.Fun (h.stage S e).punctured S.punctured := (h.enlarged e).forward

noncomputable def indexIso (e : f.map.app s = S.globe.label) :
    SimpIso (nerve (h.stage S e).punctured) (nerve S.punctured) :=
  (h.enlarged e).nerveIso

theorem proper {R : Support C} (a : S.Proper R) :
    (h.stage S e).Proper R where
  nonglobe i := a.nonglobe ((h.indices S e).obj i)
  overlap i := (h.same_cut i.label).trans (a.overlap ((h.indices S e).obj i))

theorem principal_cut :
    cut E (h.stage S e).globe.label = cut B S.globe.label :=
  (h.same_cut s).trans (congrArg (cut B) e)

theorem leg (i : (h.stage S e).punctured.Obj) :
    (h.stage S e).leg i = S.leg ((h.indices S e).obj i) := rfl

end PairMap.Excision

end WeakUnits.Theta.Attachment
