module
public import WeakUnits.ExcisionLocalValues
public import WeakUnits.InvertibleReindex

@[expose] public section

/-! # The actual isomorphism on coherent families under excision -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
variable {Q : SetPre C} {E : Part Q}
namespace PairMap.Excision
variable {f : PairMap E B} (h : f.Excision)
variable (S : Stage B) {s : Q.obj S.globe.src} (e : f.map.app s = S.globe.label)
variable (d : Problem B T U)

def coefficients : Diagram.NatMap ((S.family d).reindex (h.indices S e))
    ((h.stage S e).family (f.pull d)) :=
  ⟨fun i => f.localMap d i.label,fun _ _ => rfl⟩

def returnCoefficients : Diagram.NatMap ((h.stage S e).family (f.pull d))
    ((S.family d).reindex (h.indices S e)) :=
  ⟨fun i => h.recoverLocal d i.label,fun _ _ => rfl⟩

def coefficientIso :
    SimpIso ((S.family d).reindex (h.indices S e)).limit ((h.stage S e).family (f.pull d)).limit :=
  ⟨(h.coefficients S e d).onLimit,(h.returnCoefficients S e d).onLimit,fun _ => rfl,fun _ => rfl⟩

noncomputable def coneIso :
    SimpIso (S.family d).limit ((h.stage S e).family (f.pull d)).limit :=
  ((S.family d).reindexIso (h.indices S e) (h.enlarged e).backward
    (h.enlarged e).left_index (h.enlarged e).right_index).seq (h.coefficientIso S e d)

def onGlobe : SimpIso (S.target d) ((h.stage S e).target (f.pull d)) :=
  h.adjust d s e

theorem obstruction_natural (a : (S.family d).limit.obj 0) :
    (h.stage S e).obstruction (f.pull d) ((h.coneIso S e d).to.app a) =
      ((induced (h.indices S e)).thenMap (S.obstruction d a)).thenMap (h.onGlobe S e d).to := by
  apply Map.ext
  intro n p
  apply Subtype.ext
  exact (h.adjust_value d s e ((S.obstruction d a).app (p.post (h.indices S e)))).symm

end PairMap.Excision

end WeakUnits.Theta.Attachment
