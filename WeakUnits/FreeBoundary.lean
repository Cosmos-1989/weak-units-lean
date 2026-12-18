module
public import WeakUnits.ExpansionLift

@[expose] public section

/-! # Separating the boundary identifications of an attachment -/
namespace WeakUnits.Theta
open Site
namespace Unfold
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

/-- A face of a section outside the given subpresheaf. -/
structure Face (A : Part K) (x : C.Obj) where
  shape : C.Obj
  sectionAt : K.obj shape
  out : ¬ A.has sectionAt
  leg : C.hom x shape

namespace Face
variable (s : Face A y)
def val := K.res s.leg s.sectionAt
def pre (f : C.hom x y) : Face A x := ⟨s.shape,s.sectionAt,s.out,C.mul f s.leg⟩

/-- Face inclusions are identified along restrictions between new
sections. Two boundary faces with equal values can still be different. -/
def Rel (a b : Face A y) :=
  ∃ f : C.hom a.shape b.shape, K.res f b.sectionAt = a.sectionAt ∧ C.mul a.leg f = b.leg

theorem Rel.pre {a b : Face A y} (h : Rel a b) (f : C.hom x y) : Rel (a.pre f) (b.pre f) := by
  obtain ⟨r,l,k⟩ := h
  exact ⟨r,l,(C.assoc _ _ _).trans (congrArg (C.mul f) k)⟩

theorem Rel.val {a b : Face A x} (h : Rel a b) : a.val = b.val := by
  obtain ⟨f,e,w⟩ := h
  unfold Face.val
  rw [← e,K.comp,w]
end Face

def cls (s : Face A x) : Quot (@Face.Rel C x K A) := Quot.mk _ s

def obj (A : Part K) : SetPre C where
  obj x := Quot (Face.Rel (A := A) (y := x))
  res f := Quot.lift (fun s => cls (s.pre f)) (fun _ _ h => Quot.sound (h.pre f))
  ident := by
    intro x s
    induction s using Quot.ind with
    | _ a =>
      change cls (a.pre (C.unit x)) = cls a
      unfold Face.pre
      rw [C.left]
  comp := by
    intro x y z f g s
    induction s using Quot.ind with
    | _ a =>
      change cls ((a.pre g).pre f) = cls (a.pre (C.mul f g))
      simp only [Face.pre,C.assoc]

def forget (A : Part K) : NatMap (obj A) K where
  app := Quot.lift Face.val (fun _ _ h => h.val)
  natural := by
    intro x y f s
    induction s using Quot.ind with
    | _ a => exact (K.comp f a.leg a.sectionAt).symm

def rim (A : Part K) : Part (obj A) where
  has s := A.has ((forget A).app s)
  stable f _ h := (forget A).natural f _ |>.symm ▸ A.stable f h
end Unfold
end WeakUnits.Theta
