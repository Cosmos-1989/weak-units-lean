module
public import WeakUnits.SpaceLower
public import WeakUnits.LiftAttachment
public import WeakUnits.SpatialPasting

@[expose] public section

/-! # The three consecutive attachments in one category of presheaves

The lower nerve is identified by a natural isomorphism. The attaching
part and the codomain are subobjects of the same set-valued nerve,
so the comparison is the inclusion of an actual pushout.
-/
namespace WeakUnits.Theta
open Site
variable {n : Nat} {L H : SetPre (theta n)} {I : Type} {z : (theta n).Obj}

structure NerveStep (L H : SetPre (theta n)) (I : Type) (z : (theta n).Obj) where
  old : Part H
  start : SetIso old.asPre L
  domain : Part H
  attachment : Globes old domain I z
  tested : SegalTest domain (full H)

namespace NerveStep
variable (s : NerveStep L H I z)

noncomputable def raise : NerveStep (L.pull (Reduction.top n).r) (H.pull (Reduction.top n).r)
    I ((Reduction.top n).i.obj z) where
  old := s.old.pull (Reduction.top n).r
  start := s.start.pull (Reduction.top n).r
  domain := s.domain.pull (Reduction.top n).r
  attachment := Globes.raise s.attachment
  tested := SegalTest.raise s.tested

noncomputable def comparison : NatMap s.domain.asPre H := s.domain.embed

theorem monic (x) : Function.Injective (@s.comparison.app x) :=
  fun _ _ e => Subtype.ext e

noncomputable def inc : NatMap L H := s.start.inv.seq s.old.embed

noncomputable def boundary (i : I) : NatMap ((Support.thetaSystem n).proper z).asPre L where
  app t := s.start.to.app ⟨_,(s.attachment.boundary i t.val).mpr t.property⟩
  natural f t := (congrArg s.start.to.app (Subtype.ext
    ((s.attachment.atCell i).natural f t.val))).trans (s.start.to.natural _ _)

theorem commutes (i : I) {x} (f : (theta n).hom x z)
    (h : ((Support.thetaSystem n).proper z).has f) :
    s.inc.app ((s.boundary i).app (x := x) ⟨f,h⟩) = (s.attachment.atCell i).app f :=
  congrArg Subtype.val (s.start.left ⟨_,(s.attachment.boundary i f).mpr h⟩)

end NerveStep
end WeakUnits.Theta

namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse
variable {P : Rules} {Z : Three P} (C : Computad Z)

noncomputable def pathStep :
    NerveStep (discrete (theta 1) C.graph.Obj) C.graph.nerve₁ P.Edge (topGlobe 1).obj where
  old := C.graph.grade₁.lower
  start := C.graph.objects₁.symm
  domain := C.graph.edges.generated
  attachment := C.graph.edges.attach (thetaClosed 1) (thetaGlobeSplit 1)
  tested := fun fib ret seg => C.graph.paste₁ fib ret seg

noncomputable def planeStep :
    NerveStep (C.graph.nerve₁.pull (Reduction.top 1).r) C.nerve₂ P.Box (topGlobe 2).obj where
  old := C.grade₂.lower
  start := C.lowerIso₂
  domain := C.boxes.generated
  attachment := C.boxes.attach (thetaClosed 2) (thetaGlobeSplit 2)
  tested := fun fib ret seg => C.paste₂ fib ret seg

noncomputable def spaceStep :
    NerveStep (C.nerve₂.pull (Reduction.top 2).r) C.nerve₃ Z.shape.Box (topGlobe 3).obj where
  old := C.grade₃.lower
  start := C.lowerIso₃
  domain := C.cubes.generated
  attachment := C.cubes.attach (thetaClosed 3) (thetaGlobeSplit 3)
  tested := fun fib ret seg => C.paste₃ fib ret seg

noncomputable def zero : SetPre (theta 4) := discrete (theta 4) C.graph.Obj
noncomputable def one : SetPre (theta 4) :=
  ((C.graph.nerve₁.pull (Reduction.top 1).r).pull (Reduction.top 2).r).pull (Reduction.top 3).r
noncomputable def two : SetPre (theta 4) :=
  (C.nerve₂.pull (Reduction.top 2).r).pull (Reduction.top 3).r
noncomputable def three : SetPre (theta 4) := C.nerve₃.pull (Reduction.top 3).r

noncomputable def disk₁ : (theta 4).Obj :=
  (Reduction.top 3).i.obj ((Reduction.top 2).i.obj ((Reduction.top 1).i.obj (topGlobe 1).obj))
noncomputable def disk₂ : (theta 4).Obj :=
  (Reduction.top 3).i.obj ((Reduction.top 2).i.obj (topGlobe 2).obj)
noncomputable def disk₃ : (theta 4).Obj := (Reduction.top 3).i.obj (topGlobe 3).obj

noncomputable def first : NerveStep C.zero C.one P.Edge disk₁ := C.pathStep.raise.raise.raise
noncomputable def second : NerveStep C.one C.two P.Box disk₂ := C.planeStep.raise.raise
noncomputable def third : NerveStep C.two C.three Z.shape.Box disk₃ := C.spaceStep.raise

end WeakUnits.Rewriting.Computad
