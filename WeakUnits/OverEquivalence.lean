module
public import WeakUnits.SpacesOver

@[expose] public section

/-! # Equivalences in a slice and their behaviour under change of the base -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B R : Simp}

namespace Over
variable {P Q T D : Over Z} {a : Hom P Q} {b : Hom Q T}

namespace Equiv

theorem forget (h : Equiv a) : HEquiv a.map := by
  obtain ⟨r,l,g⟩ := h
  exact ⟨r.map,l.forget,g.forget⟩

theorem of_trivial (t : TrivialFibration a.map) : Equiv a := by
  obtain ⟨s⟩ := TrivialFibration.contracts t
  let i : Hom Q P := ⟨s.sectionMap,fun y => (a.base _).symm.trans (congrArg Q.proj.app (s.right y))⟩
  exact ⟨i,.step ⟨⟨s.run,s.natural,s.start,s.finish⟩,fun x u =>
    (a.base _).symm.trans ((congrArg Q.proj.app (s.over x u)).trans (a.base x))⟩,
    .of_eq (Hom.ext s.right)⟩

theorem comp (l : Equiv a) (r : Equiv b) : Equiv (a.seq b) := by
  obtain ⟨i,h,k⟩ := l
  obtain ⟨j,m,t⟩ := r
  exact ⟨j.seq i,((m.pre a).post i).trans h,((k.pre j).post b).trans t⟩

theorem change {c : Hom P Q} (e : Zigzag a c) (h : Equiv a) : Equiv c := by
  obtain ⟨i,l,r⟩ := h
  exact ⟨i,(e.symm.post i).trans l,(e.symm.pre i).trans r⟩

theorem left (l : Equiv a) (h : Equiv (a.seq b)) : Equiv b := by
  obtain ⟨i,m,t⟩ := l
  exact change (t.post b) (comp (a := i) ⟨a,t,m⟩ h)

theorem right (r : Equiv b) (h : Equiv (a.seq b)) : Equiv a := by
  obtain ⟨i,m,t⟩ := r
  exact change (m.pre a) (comp h (b := i) ⟨b,t,m⟩)

end Equiv

def total (P : Over Z) (p : Map Z Y) : Over Y := ⟨P.space,P.proj.thenMap p⟩

def Hom.total (a : Hom P Q) (p : Map Z Y) : Hom (P.total p) (Q.total p) :=
  ⟨a.map,fun t => congrArg p.app (a.base t)⟩

theorem Zigzag.total {c : Hom P Q} (s : Zigzag a c) (p : Map Z Y) :
    Zigzag (a.total p) (c.total p) := by
  induction s with
  | step e => exact .step ⟨e.toHomotopy,fun x u => congrArg p.app (e.fixed x u)⟩
  | symm _ e => exact .symm e
  | trans _ _ h g => exact .trans h g

theorem Equiv.total (l : Equiv a) (p : Map Z Y) : Equiv (a.total p) := by
  obtain ⟨i,m,t⟩ := l
  exact ⟨i.total p,m.total p,t.total p⟩

end Over
end WeakUnits.Pasting
