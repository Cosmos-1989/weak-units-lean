module
public import WeakUnits.FreePresentation

@[expose] public section

/-! # The separated cell represents assignments on its interior -/
namespace WeakUnits.Theta
open Site
namespace Unfold
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

/-- A prescribed value on each interior section, compatible with the
operators between them. No value on its boundary has yet been chosen. -/
structure Assignment (A : Part K) (L : SetPre C) where
  val : ∀ {x} (s : K.obj x), ¬ A.has s → L.obj x
  law : ∀ {x y} (f : C.hom x y) (s : K.obj y) (t : K.obj x) h k,
    K.res f s = t → L.res f (val s h) = val t k

namespace Assignment
variable (a : Assignment A L)

def map : NatMap (obj A) L where
  app := Quot.lift (fun s : Face A _ => L.res s.leg (a.val s.sectionAt s.out)) (by
    intro u v e
    obtain ⟨f,h,k⟩ := e
    rw [← a.law _ _ _ v.out u.out h,L.comp,k])
  natural := by
    intro x y f s
    induction s using Quot.ind with
    | _ u => exact (L.comp _ _ _).symm

theorem at_inside (s : K.obj x) (h : ¬ A.has s) :
    a.map.app (interior s h) = a.val s h := L.ident _

theorem from_interior {M : SetPre C} {f g : NatMap (obj A) M}
    (e : ∀ {x} (s : K.obj x) (h : ¬ A.has s),
      f.app (interior s h) = g.app (interior s h)) : f = g := by
  apply NatMap.ext
  intro x t
  induction t using Quot.ind with
  | _ u =>
    have q : (obj A).res u.leg (interior u.sectionAt u.out) = cls u := by
      change cls (Face.pre _ _) = cls u
      unfold Face.pre
      simp only [C.right]
    change f.app (cls u) = g.app (cls u)
    rw [← q,f.natural,g.natural,e]
end Assignment
end Unfold
end WeakUnits.Theta
