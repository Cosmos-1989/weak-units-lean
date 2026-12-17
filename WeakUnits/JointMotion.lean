module
public import WeakUnits.JointValues
public import WeakUnits.FibrantPreimage

@[expose] public section

/-! # Acting on vertex labels by endomorphisms of the incident indexing nerves -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

open Bar (nerve)
variable {A} {N : Nat}

abbrev VertexNerve (F : Index V W) (S : Shape C) (i : Fin (S.len+1)) :=
  nerve (AtVertex F (S := S) i)

abbrev Motions (F : Index V W) (S : Shape C) :=
  ∀ i, Map (VertexNerve F S i) (VertexNerve F S i)

def moveValues (A : Boundary P Z) (H : Motions F S) :
    Over.Hom (jointBase A F S).limit (jointBase A F S).limit where
  map :=
    { app := fun s => ⟨s.value,
        ⟨fun p u => ⟨Z.act u s.value,fun i => valueAt s ((H i.val).app (see p i)) u,
          fun i => value_over s ((H i.val).app (see p i)) u⟩,by
          intro k m v p u
          refine Record.ext (Z.comp v u _) (fun i => ?_)
          refine (value_move s _ u v).trans ?_
          exact congrArg (fun z => valueAt s (i := i.val) z (v.comp u)) ((H i.val).natural v (see p i)).symm⟩,
        fun _ _ => rfl⟩
      natural := fun u s => Bar.Diagram.Base.Section.ext rfl
        (Bar.Cone.ext fun _ v => Record.ext (Z.comp v u _) (fun _ => rfl)) }
  base _ := rfl

theorem no_motion (A : Boundary P Z) (F : Index V W) (S : Shape C) :
    moveValues (F := F) (S := S) A (fun _ => Pasting.identity _) = Over.ident _ :=
  Over.Hom.ext fun t => Bar.Diagram.Base.Section.ext rfl
    (Bar.Cone.ext fun p u => Record.ext (t.constant p u).symm (fun _ => rfl))

def motionPath (A : Boundary P Z) {H G : Motions F S}
    (d : ∀ i, Pasting.Homotopy (H i) (G i)) :
    Over.Path (moveValues A H) (moveValues A G) where
  run s t := ⟨s.value,
    ⟨fun p u => ⟨Z.act u s.value,fun i => valueAt s ((d i.val).run (see p i) (u.comp t)) u,
      fun i => value_over s ((d i.val).run (see p i) (u.comp t)) u⟩,by
      intro k m v p u
      refine Record.ext (Z.comp v u _) (fun i => ?_)
      refine (value_move s _ u v).trans ?_
      exact congrArg (fun z => valueAt s (i := i.val) z (v.comp u))
        ((d i.val).natural v (see p i) (u.comp t)).symm⟩,fun _ _ => rfl⟩
  natural u _ _ := Bar.Diagram.Base.Section.ext rfl
    (Bar.Cone.ext fun _ v => Record.ext (Z.comp v u _) (fun _ => rfl))
  start s := Bar.Diagram.Base.Section.ext rfl (Bar.Cone.ext fun p u =>
    Record.ext rfl fun i => congrArg (fun z => valueAt s (i := i.val) z u) ((d i.val).start (see p i)))
  finish s := Bar.Diagram.Base.Section.ext rfl (Bar.Cone.ext fun p u =>
    Record.ext rfl fun i => congrArg (fun z => valueAt s (i := i.val) z u) ((d i.val).finish (see p i)))
  fixed _ _ := rfl

theorem motion_still (A : Boundary P Z) {H G : Motions F S}
    (d : ∀ i, Pasting.Homotopy (H i) (G i)) :
    (motionPath A d).Still (constantJoints A F S).map.range := by
  rintro _ _ ⟨s,rfl⟩ _
  rfl

end
end Rect
end Positive
end WeakUnits.Theta
