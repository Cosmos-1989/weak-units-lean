module
public import WeakUnits.GeneratorReplacement

@[expose] public section

/-! # Functoriality of the fixed-boundary span on substitutions of labelled towers -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

variable {R : Tower X} {S : Tower Y} {T : Tower Z} {x : (theta 4).Obj}

structure Arrow (R : Tower X) (S : Tower Y) where
  target : Transform X Y
  gen : Third R.boxes S.boxes
  square : R.cubes.label.seq (target.level 0) = gen.three.seq S.cubes.label

namespace Arrow
variable (p : Arrow R S) (q : Arrow S T)

def id (R : Tower X) : Arrow R R := ⟨Transform.id _,Map₃.ident R.base,rfl⟩

def seq (p : Arrow R S) (q : Arrow S T) : Arrow R T where
  target := p.target.thenMap q.target
  gen := p.gen.seq q.gen
  square := (congrArg (fun f => NatMap.seq f (q.target.level 0)) p.square).trans
    (congrArg p.gen.three.seq q.square)

theorem projected : R.project.thenMap p.target = p.gen.three.const.thenMap S.project := by
  change ((Reduction.top 3).extend R.cubes.labelling).thenMap p.target =
    p.gen.three.const.thenMap ((Reduction.top 3).extend S.cubes.labelling)
  erw [R.cubes.recovers,S.cubes.recovers,Cellular.Choice.vertices,p.square]
  rfl

def spanMap : Transform R.span S.span :=
  (height 4).change _ _ p.projected

def nerveMap : NatMap R.nerve S.nerve := p.spanMap.pi

theorem left : p.spanMap.thenMap S.span.toPi = R.span.toPi.thenMap p.nerveMap.const :=
  p.spanMap.pi_square.symm

theorem right : p.spanMap.thenMap (assignedMap S.map) = (assignedMap R.map).thenMap p.target :=
  rfl

theorem lower₃ (t : R.base.three.obj x) :
    p.nerveMap.app (R.emb₃.app t) = S.emb₃.app (p.gen.three.app t) := by
  have e := (height 4).change_lift _ _ p.projected
  let a := (height 4).lift R.project
  exact (congrArg (fun f : Transform R.span S.nerve.const =>
    (f.val x).app ((a.val x).app (m := 0) t)) p.left.symm).trans
      (congrArg (S.span.toPi.val x).app
        (congrArg (fun f : Transform R.base.three.const S.span => (f.val x).app (m := 0) t) e))

theorem span_id (R : Tower X) : (id R).spanMap = Transform.id R.span := rfl
theorem span_seq : (p.seq q).spanMap = p.spanMap.thenMap q.spanMap := rfl

theorem nerve_id (R : Tower X) : (id R).nerveMap = reflMap R.nerve :=
  NatMap.ext fun t => Quotient.inductionOn t fun _ => rfl

theorem nerve_seq : (p.seq q).nerveMap = p.nerveMap.seq q.nerveMap :=
  NatMap.ext fun t => Quotient.inductionOn t fun _ => rfl
end Arrow
end Tower
end
end WeakUnits.Rewriting.Construction
