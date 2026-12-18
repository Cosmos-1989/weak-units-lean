module
public import WeakUnits.ResolutionComparison

@[expose] public section

/-! # Strict extension problems calculated on the resolution -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Resolution
open Ran
variable {z : C.Obj}

abbrev coherentDiagram (T : Pre C) := diagram (replace (whole T))

def readFamily (f : Transform X (coherentDiagram T)) :
    Mor ((whole X).tensor (simplex 0)) (replace (whole T)) where
  val x := ⟨fun t => (f.val x).app t.1, fun u t => (f.val x).natural u t.1⟩
  natural g _ t := f.natural g t.1

def forwardMap (f : Transform X (coherentDiagram T)) : Transform (resolve X) T where
  val x :=
    { app := fun a => (T.act a.leg).app (eval (family (readFamily f)) a.path (Arrow.drop _) a.simplex)
      natural := by
        intro m n u a
        change Cell X x n at a
        refine Eq.trans ?_ ((T.act a.leg).natural u _)
        refine Eq.trans (T.comp _ _ _).symm ?_
        exact congrArg (T.act a.leg).app
          (eval_move (family (readFamily f)) a.path (Arrow.drop _) u a.simplex).symm }
  natural g a := (T.comp g a.leg _).symm

abbrev LocalPath (C : Cat) (x : C.Obj) (n) := Bar.String (OverId (Wide.all C) x) n

def entry (p : LocalPath C x m) (t : (X.obj x).obj n) (u : Arrow m n) :
    Cell X p.first.src m :=
  ⟨baseString p,C.unit _,feed (whole X) p t u⟩

theorem move (p : LocalPath C x m) (t : (X.obj x).obj n) (u : Arrow m n) (v : Arrow k m) :
    (entry (X := X) p t u).pull v =
      (entry (X := X) (p.res v) t (v.comp u)).pre (p.front v).leg :=
  Cell.eq ((C.left _).trans (C.right _).symm) (feed_move (whole X) p t u v)

def assemble (g : Transform (resolve X) T) (t : (X.obj x).obj n) :
    ((coherentDiagram T).obj x).obj n where
  val p u := (g.val _).app (entry (X := X) p t u)
  natural v p u :=
    ((g.val _).natural v _).symm.trans
      ((congrArg (g.val _).app (move (X := X) p t u v)).trans (g.natural _ _))

def backwardMap (g : Transform (resolve X) T) : Transform X (coherentDiagram T) where
  val x :=
    { app := fun t => assemble g t
      natural := fun u t => Bar.Cone.ext fun p v =>
        congrArg (g.val _).app (Cell.eq rfl
          (congrArg (X.act p.last.arrow).app ((X.obj _).comp v u t))) }
  natural := by
    intro x y n f t
    refine Bar.Cone.ext fun p u => congrArg (g.val _).app (Cell.eq rfl ?_)
    exact (congrArg (X.act p.last.arrow).app ((X.act f).natural u t).symm).trans
      (X.comp _ _ _)

theorem roundtrip (f : Transform X (coherentDiagram T)) :
    backwardMap (forwardMap f) = f := by
  apply Transform.ext
  intro x n t
  apply Bar.Cone.ext
  intro m p u
  refine (T.ident _).trans ?_
  exact congrArg (fun a : Mor ((whole X).tensor (simplex 0)) (replace (whole T)) =>
    ((a.val x).app (m := n) (t,Arrow.drop n)).val p u) (write_read (readFamily f))

theorem natural (a : Transform X Y) (g : Transform (resolve Y) T) :
    backwardMap ((lift a).thenMap g) = a.thenMap (backwardMap g) := by
  apply Transform.ext
  intro x n t
  apply Bar.Cone.ext
  intro m p u
  exact congrArg (g.val _).app (Cell.eq rfl
    ((a.natural _ _).trans (congrArg (Y.act p.last.arrow).app ((a.val x).natural u t))))

theorem extend_forward {a : Transform X Y} (h : Extends (lift a) T) :
    Extends a (coherentDiagram T) := by
  intro f
  obtain ⟨w,e⟩ := h (forwardMap f)
  exact ⟨backwardMap w,(natural a w).symm.trans
    ((congrArg backwardMap e).trans (roundtrip f))⟩

theorem entry_principal (a : Cell X x n) :
    (entry (X := X) (principal a.path (identical _)) a.simplex (Arrow.ident _)).pre a.leg = a := by
  apply Cell.eq (p := a.path)
  · exact C.right _
  change (X.act (principal _ _).last.arrow).app ((X.obj _).act _ _) = _
  erw [principal_last,(X.obj _).ident]
  exact X.ident _

theorem reverse (g : Transform (resolve X) T) :
    forwardMap (backwardMap g) = g := by
  apply Transform.ext
  intro x n a
  change Cell X x n at a
  refine (congrArg (T.act a.leg).app
    (at_principal (readFamily (backwardMap g)) a.path (Arrow.drop n) a.simplex)).trans ?_
  exact (g.natural a.leg _).symm.trans (congrArg (g.val x).app (entry_principal a))

theorem extensions {a : Transform X Y} :
    Extends (lift a) T ↔ Extends a (coherentDiagram T) := by
  refine ⟨extend_forward,?_⟩
  intro h f
  obtain ⟨w,e⟩ := h (backwardMap f)
  refine ⟨forwardMap w,?_⟩
  have z := ((natural a (forwardMap w)).trans (by rw [roundtrip])).trans e
  exact (reverse _).symm.trans ((congrArg forwardMap z).trans (reverse _))

end Resolution

end
end Entire
end Positive
end WeakUnits.Theta
