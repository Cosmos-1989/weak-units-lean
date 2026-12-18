module
public import WeakUnits.FreeBoundary

@[expose] public section

/-! # The new sections and their collapse operators survive boundary separation -/
namespace WeakUnits.Theta
open Site
namespace Unfold
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

def interior (s : K.obj x) (h : ¬ A.has s) : (obj A).obj x :=
  cls ⟨x,s,h,C.unit x⟩

theorem project (s : K.obj x) (h : ¬ A.has s) : (forget A).app (interior s h) = s :=
  K.ident _

theorem fresh (s : K.obj x) (h : ¬ A.has s) : ¬ (rim A).has (interior s h) :=
  fun k => h (project s h ▸ (show A.has ((forget A).app _) from k))

theorem recover (s : (obj A).obj x) (h : ¬ (rim A).has s) :
    interior ((forget A).app s) h = s := by
  induction s using Quot.ind with
  | _ a =>
    apply Quot.sound
    exact ⟨a.leg,rfl,C.left _⟩

theorem inj {s t : (obj A).obj x} (h : ¬ (rim A).has t)
    (e : (forget A).app s = (forget A).app t) : s = t := by
  have a : ¬ (rim A).has s := fun k => h (show A.has ((forget A).app t) from e ▸ k)
  rw [← recover s a,← recover t h]
  exact congrArg (fun u : {u : K.obj x // ¬ A.has u} => interior u.val u.property)
    (show (⟨_,a⟩ : {u : K.obj x // ¬ A.has u}) = ⟨_,h⟩ from Subtype.ext e)

theorem face {s : K.obj y} {t : K.obj x} {f : C.hom x y}
    {h : ¬ A.has s} {k : ¬ A.has t} :
    (obj A).res f (interior s h) = interior t k ↔ K.res f s = t := by
  have e := (forget A).natural f (interior s h)
  rw [project] at e
  exact ⟨fun l => e.symm.trans ((congrArg _ l).trans (project _ _)),
    fun l => inj (fresh t k) (e.trans (l.trans (project _ _).symm))⟩

open Collapse (Nondegenerate)

theorem reduced (s : (obj A).obj x) (h : ¬ (rim A).has s)
    (w : Nondegenerate S (obj A) s) : Nondegenerate S K ((forget A).app s) := by
  intro y p v b e
  have d : ¬ A.has b := fun k => h (show A.has ((forget A).app s) from e ▸ A.stable p k)
  exact w p v (interior b d) (inj h (by rw [(forget A).natural,project,e]))

theorem preserves {s : K.obj x} (h : ¬ A.has s) (k : Preserves (X := K) S s) :
    Preserves (X := obj A) S (interior s h) := by
  intro y f l
  intro z p g a e
  refine k f l p g ((forget A).app a) ?_
  rw [← (forget A).natural,e,(forget A).natural,project]
end Unfold
end WeakUnits.Theta
