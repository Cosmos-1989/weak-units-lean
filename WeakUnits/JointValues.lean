module
public import WeakUnits.SpineRestriction
public import WeakUnits.VertexContraction
public import WeakUnits.IncidentStrings

@[expose] public section

/-! # Reading a coherent family of labels at a specified joint -/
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

theorem atV_persists : Bar.Persistent (Intervals F S) (contains i) := fun g h => next_contains g h

def see (p : Bar.String (Intervals F S) m) (i : Vtx p.first) :
    Bar.String (AtVertex F (S := S) i.val) m := p.focus atV_persists i.property

def valueAt (s : (jointBase A F S).Section n) (p : Bar.String (AtVertex F (S := S) i) m)
    (u : Arrow m n) : (tip P).obj m :=
  (s.cone.val (p.post (Bar.forget _ _)) u).item ⟨i,p.first.property⟩

theorem value_over (s : (jointBase A F S).Section n)
    (p : Bar.String (AtVertex F (S := S) i) m) (u : Arrow m n) :
    (A.proj (pt C)).app (valueAt s p u) = Z.act u s.value :=
  ((s.cone.val (p.post (Bar.forget _ _)) u).fits ⟨i,p.first.property⟩).trans (s.constant _ u)

theorem value_move (s : (jointBase A F S).Section n)
    (p : Bar.String (AtVertex F (S := S) i) m) (u : Arrow m n) (v : Arrow k m) :
    (tip P).act v (valueAt s p u) = valueAt s (p.res v) (v.comp u) :=
  congrArg (fun z => Record.item z ⟨i,p.first.property⟩)
    (s.cone.natural v (p.post (Bar.forget _ _)) u)

variable (A) (F : Index V W) (S : Shape C)

def constantJoints : Over.Hom (A.key S.len) (jointBase A F S).limit where
  map :=
    { app := fun t => ⟨t.key,
        ⟨fun _ u => ⟨Z.act u t.key,fun i => (tip P).act u (t.item i.val),
          fun _ => ((A.proj _).natural u _).trans (congrArg (Z.act u) (t.fits _))⟩,
        fun v _ u => Record.ext (Z.comp v u _) (fun _ => (tip P).comp v u _)⟩,fun _ _ => rfl⟩
      natural := fun u t => Bar.Diagram.Base.Section.ext rfl (Bar.Cone.ext fun _ v =>
        Record.ext (Z.comp v u _) fun i => (tip P).comp v u (t.item i.val)) }
  base _ := rfl

end
end Rect
end Positive
end WeakUnits.Theta
