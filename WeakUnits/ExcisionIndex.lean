module
public import WeakUnits.ExcisionSolutions

@[expose] public section

/-! # Excision identifies the ordinary categories of new presentations -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
variable {Q : SetPre C} {E : Part Q}
namespace PairMap.Excision
variable {f : PairMap E B} (h : f.Excision)

def forward : Ordinary.Fun (index E) (index B) where
  obj i := ⟨i.src,f.map.app i.label,fun a => i.out (h.old _ a)⟩
  map u := ⟨u.val,(f.map.natural u.val _).symm.trans (congrArg f.map.app u.property)⟩
  one _ := rfl
  mul _ _ := rfl

noncomputable def liftFresh (i : Fresh B) : Fresh E :=
  ⟨i.src,(h.onto _ i.out).choose,fun r => i.out
    ((congrArg B.has (h.onto _ i.out).choose_spec).mp (f.carry _ r))⟩

theorem value (i : Fresh B) : f.map.app (h.liftFresh i).label = i.label :=
  (h.onto _ i.out).choose_spec

include h in
theorem reflects {s : Q.obj x} {t : Q.obj y} (n : ¬ E.has s) (u : C.hom x y)
    (e : P.res u (f.map.app t) = f.map.app s) : Q.res u t = s := by
  have k := (f.map.natural u t).trans e
  have l : ¬ E.has (Q.res u t) := fun a => n (h.old _
    ((congrArg B.has k).mp (f.carry _ a)))
  exact h.one _ _ l n k

noncomputable def backward : Ordinary.Fun (index B) (index E) where
  obj := h.liftFresh
  map {i j} u := ⟨u.val,h.reflects (h.liftFresh i).out u.val
    ((congrArg (P.res u.val) (h.value j)).trans (u.property.trans (h.value i).symm))⟩
  one _ := rfl
  mul _ _ := rfl

theorem same_object {s t : P.obj x} {m : ¬ B.has s} {n : ¬ B.has t} (e : s = t) :
    Fresh.mk x s m = Fresh.mk x t n := by cases e; rfl

theorem from_to (i : Fresh B) : h.forward.obj (h.backward.obj i) = i :=
  same_object (h.value i)

theorem to_from (i : Fresh E) : h.backward.obj (h.forward.obj i) = i :=
  same_object (h.one _ i.label (h.liftFresh (h.forward.obj i)).out i.out (h.value (h.forward.obj i)))

end PairMap.Excision

end WeakUnits.Theta.Attachment
