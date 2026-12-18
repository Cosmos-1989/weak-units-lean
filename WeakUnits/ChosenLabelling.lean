module
public import WeakUnits.CellularCompletion

@[expose] public section

/-! # Naturality on vertices and extension of a nerve step with the chosen shapes -/
namespace WeakUnits.Theta
open Site
namespace Cellular
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

variable {I : Type} {T V : SetPre C}

variable {P : Shapes C I} {R : Layers A P} {U : Fillers P T} {a : Label A T}


open SmallObject Positive.Entire Positive.Realization
open Positive.Realization.Completion.Specified (choose)
noncomputable section
variable {n : Nat} {X Y : Pre (theta n)} {B : Type} {D : Shapes (theta n) I}

namespace Choice
open Completion.Specified (obj map)
variable {J : B → Test (theta n)} (k : Includes J D)

theorem vertices {H : SetPre C} {X Y : Pre C} (a : NatMap H (X.level 0)) (f : Transform X Y) :
    a.fromVertices.thenMap f = (a.seq (f.level 0)).fromVertices :=
  Transform.ext fun x {_} t => (f.val x).natural (Pasting.Arrow.drop _) (a.app t)

theorem preserved (f : Transform X Y) :
    Preserves (fillers J k X) (fillers J k Y) ((Completion.Specified.map J f).level 0) := by
  intro i a
  have l := carries J f _ _ (k i).choose_spec a.map.fromVertices
  change (take J k i a.map.fromVertices).thenMap _ =
    take J k i (a.map.fromVertices.thenMap (Completion.Specified.map J f)) at l
  rw [vertices] at l
  apply NatMap.ext
  intro x s
  exact congrArg (fun t => (Transform.val t x).app (m := 0) (⟨s,trivial⟩ :
    (full (D.obj i)).asPre.obj x)) l

end Choice
end
end Cellular

namespace NerveStep
open Cellular
variable {n : Nat} {K L H : SetPre (theta n)} {I J : Type} {w z : (theta n).Obj}
    {s : NerveStep L H J w} {d : GlobeFaces (Support.thetaSystem n) z w}
    {P : Shapes (theta n) I} {a : NatMap L K} {b : J → K.obj w}
    (g : s.Fits d a b) (R : Layers s.domain P) (U : Fillers P K)

noncomputable def firstLabel (g : s.Fits d a b) : NatMap s.domain.asPre K :=
  (s.pushout a (fun i => yoneda _ (b i)) (s.glue d g)).choose

theorem labels (i : J) : (s.cell i).seq (firstLabel g) = yoneda _ (b i) :=
  (s.pushout a (fun i => yoneda _ (b i)) (s.glue d g)).choose_spec.1.2 i

theorem base_label : s.base.seq (firstLabel g) = a :=
  (s.pushout a (fun i => yoneda _ (b i)) (s.glue d g)).choose_spec.1.1

noncomputable def chosen (g : s.Fits d a b) (R : Layers s.domain P) (U : Fillers P K) :=
  R.extend U (firstLabel g).onPart

theorem chosen_extends : s.Extends a b (chosen g R U) := by
  have e : s.domain.embed.seq (chosen g R U) = firstLabel g :=
    NatMap.ext fun t => R.boundary U _ t.val t.property
  refine ⟨(congrArg s.base.seq e).trans (base_label g),fun i => ?_⟩
  have l := (congrArg (s.cell i).seq e).trans (labels g i)
  exact (congrArg NatMap.sectionAt l).trans (K.ident _)

end NerveStep
end WeakUnits.Theta
