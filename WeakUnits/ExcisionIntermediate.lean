module
public import WeakUnits.IntermediateFibreSpan
public import WeakUnits.ExcisionCoefficientIso

@[expose] public section

/-! # Excision preserves intermediate choices, the prescribed solution and its obstruction -/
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
open Stage.Intermediate (choices unpack fromSolution)

noncomputable def intermediateIso : SimpIso (choices S d) (choices (h.stage S e) (f.pull d)) :=
  ((Stage.Intermediate.iso S d).seq (h.coneIso S e d)).seq
    (Stage.Intermediate.iso _ _).symm

theorem unpack_intermediate :
    (h.intermediateIso S e d).to.thenMap (unpack (h.stage S e) (f.pull d)) =
      (unpack S d).thenMap (h.coneIso S e d).to :=
  Map.ext fun _ => Stage.Intermediate.unpack_pack _

theorem compatible_solution :
    (fromSolution S d).thenMap (h.intermediateIso S e d).to =
      (f.project d).thenMap (fromSolution (h.stage S e) (f.pull d)) := by
  apply Map.ext
  intro n a
  apply (Stage.Intermediate.iso (h.stage S e) (f.pull d)).one n
  have eq : ((fromSolution S d).thenMap (h.intermediateIso S e d).to).thenMap
      (unpack (h.stage S e) (f.pull d)) =
      ((f.project d).thenMap (fromSolution (h.stage S e) (f.pull d))).thenMap
        (unpack (h.stage S e) (f.pull d)) := by
    exact (congrArg (fun m => (fromSolution S d).thenMap m) (h.unpack_intermediate S e d)).trans
      ((congrArg (fun m => Map.thenMap m (h.coneIso S e d).to)
        (Stage.Intermediate.solution_cone S d)).trans
        (congrArg (fun m => (f.project d).thenMap m)
          (Stage.Intermediate.solution_cone (h.stage S e) (f.pull d)).symm))
  exact congrArg (fun m => Map.app m a) eq

theorem intermediate_obstruction (a : (choices S d).obj 0) :
    Stage.Intermediate.obstruction ((h.intermediateIso S e d).to.app a) =
      ((induced (h.indices S e)).thenMap (Stage.Intermediate.obstruction a)).thenMap
        (h.onGlobe S e d).to := by
  unfold Stage.Intermediate.obstruction
  have eq := congrArg (fun m => Map.app m a) (h.unpack_intermediate S e d)
  exact (congrArg ((h.stage S e).obstruction (f.pull d)) eq).trans
    (h.obstruction_natural S e d _)

end PairMap.Excision

end WeakUnits.Theta.Attachment
