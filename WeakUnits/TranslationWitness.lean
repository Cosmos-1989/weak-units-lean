module
public import WeakUnits.TriangleFibres

@[expose] public section

/-! # Recognizing equivalence of a translation using a parametrized family of triangles -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Translation
open Arc (fibre)
open Coordinates (joint)
variable {p : Map X A} {q r : Map X B} {u v : A.obj 0}

def hold (X : Simp) (u : A.obj 0) : Map X A :=
  ⟨fun _ => A.constant u _,fun t _ => (A.constant_natural u t).symm⟩

theorem hold_path (K : Simp) (e : A.cls u = A.cls v) :
    Homotopic (hold K u) (hold K v) := by
  have d : Components.Path A.edges u v := Quotient.exact e
  clear e
  induction d with
  | step h =>
    obtain ⟨z,rfl,rfl⟩ := h
    exact .step ⟨fun _ t => A.act t z,fun a _ t => (A.comp a t z).symm,
      fun _ => (A.comp (Arrow.drop _) (const 0 0) z).symm,
      fun _ => (A.comp (Arrow.drop _) (const 1 0) z).symm⟩
  | rev _ l => exact .symm l
  | concat _ _ g h => exact .trans g h

theorem hold_apply (x : K.obj 0) (f : Map K A) :
    (hold X x).thenMap f = hold X (f.app x) := Map.ext fun _ => f.natural (Arrow.drop _) x

theorem paired {a b : Map K A} (h : Homotopic a b) (d : Map K B) :
    Homotopic (joint a d) (joint b d) := by
  induction h with
  | step r => exact .step ⟨fun t u => (r.run t u,d.app t),
      fun u t s => Prod.ext (r.natural u t s) (d.natural u t),
      fun t => Prod.ext (r.start t) rfl,fun t => Prod.ext (r.finish t) rfl⟩
  | symm _ e => exact .symm e
  | trans _ _ e f => exact .trans e f

theorem cancel {f g : Map K X} {b : Map X Y} (k : HEquiv b)
    (e : Homotopic (f.thenMap b) (g.thenMap b)) : Homotopic f g := by
  obtain ⟨s,l,_⟩ := k
  exact (l.pre f).symm.trans ((e.post s).trans (l.pre g))

def Test (p : Map X A) (q r : Map X B) (u : A.obj 0) : Prop :=
  ∃ (K : Simp) (s : Map K X), Homotopic (s.thenMap p) (hold K u) ∧
    HEquiv (s.thenMap q) ∧ HEquiv (s.thenMap r)

theorem Test.change (h : Test p q r u) (e : A.cls u = A.cls v) : Test p q r v := by
  obtain ⟨K,s,d,g,l⟩ := h
  exact ⟨K,s,d.trans (hold_path K e),g,l⟩

end Translation
end WeakUnits.Pasting
