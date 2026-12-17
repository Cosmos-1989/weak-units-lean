module
public import WeakUnits.PathComposition

@[expose] public section

/-! # Embedding the nonempty paths of a computad into a strict four-dimensional nerve -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} (C : Computad Z)

open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower

structure Ambient (C : Computad Z) where
  nerve : SetPre (theta 4)
  strict : StrictSegal (Support.thetaSystem 4) nerve
  include₃ : NatMap C.three nerve
  inj : ∀ {x}, (height 4).low x → Function.Injective (@include₃.app x)
  surj : ∀ t : nerve.obj disk₃, ∃ p, include₃.app p = t

namespace Ambient
variable {C} (D : Ambient C)

noncomputable def include₂ := C.third.inc.seq D.include₃
noncomputable def include₁ := C.second.inc.seq D.include₂
noncomputable def include₀ := C.first.inc.seq D.include₁

noncomputable abbrev bottom := Family.start D.nerve D.strict

noncomputable def points : Choice D.bottom.vertices where
  X _ := C.graph.Obj
  val _ := D.include₀.app (x := disk₀)
  one _ := fun _ _ e => C.first.mono_inc (C.second.mono_inc (C.third.mono_inc (D.inj low₀ e)))
  closed p := False.elim p

abbrev Pair (C : Computad Z) := (objects C.graph.Obj).Ends

noncomputable def pairs : FaceMap (objects C.graph.Obj).next D.bottom.vertices.next where
  map a := ⟨a.wall,D.points.val _ a.src,D.points.val _ a.tgt⟩
  joint := by
    intro i a b c h
    cases h with
    | low p => exact False.elim p
    | top k => exact .top k _ _ _

noncomputable abbrev lines := D.bottom.next.pull D.pairs

structure Positive (a : Pair C) where
  path : C.graph.Globe₁
  src : path.total.src = a.src
  dst : path.total.dst = a.tgt
  ne : path.total.word ≠ []

theorem Positive.ext {a : Pair C} {p q : Positive a} (e : p.path = q.path) : p = q := by
  cases p; cases q; cases e; rfl

noncomputable def path {a : Pair C} (p : Positive a) : D.lines.vertices.X a :=
  ⟨D.include₁.app (x := disk₁) p.path,
    (D.include₁.natural (Strings.source (theta 3).pt) p.path).symm.trans
      ((congrArg D.include₁.app (C.at_vertex p.path false)).trans
        (congrArg (D.include₀.app (x := disk₀)) p.src)),
    (D.include₁.natural (Strings.target (theta 3).pt) p.path).symm.trans
      ((congrArg D.include₁.app (C.at_vertex p.path true)).trans
        (congrArg (D.include₀.app (x := disk₀)) p.dst))⟩

theorem path_one {a : Pair C} : Function.Injective (D.path (a := a)) := by
  intro p q h
  exact Positive.ext (C.second.mono_inc (C.third.mono_inc (D.inj low₁
    (congrArg Subtype.val h))))

end Ambient
end WeakUnits.Rewriting.Computad
