module
public import Geometry.IndexedCells

@[expose] public section

/-! # The span of the marks and the two ends of its cylinder -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

abbrev high (a : A.Idx) := B.upper a.1
abbrev low (a : A.Idx) := B.lower a.1
abbrev upper := (bundle (high A)).const
abbrev lower := (bundle (low A)).const
abbrev tube := (upper A).tensor (Pasting.simplex 1)

def selected : Transform (upper A) X where
  val _ := ⟨fun u => A.atCell u.1 u.2 _,fun w u => (A.vertical u.1 u.2 w).symm⟩
  natural f u := (A.horizontal u.1 f u.2 _).symm

def collapse : Transform (upper A) (lower A) where
  val _ := ⟨fun u => ⟨u.1,C.mul u.2 (B.arrow u.1.1)⟩,fun _ _ => rfl⟩
  natural f u := congrArg (Sigma.mk u.1) (C.assoc f u.2 (B.arrow u.1.1))

def endMap (i : Fin 2) : Transform (upper A) (tube A) :=
  ⟨fun _ => ⟨fun u => (u,const i _),fun _ _ => rfl⟩,fun _ _ => rfl⟩

def bottom : Transform (lower A) A.attach :=
  ⟨fun _ => ⟨fun u => A.bottom u.1 u.2 _,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def segment : Transform (tube A) A.attach :=
  ⟨fun _ => ⟨fun u => A.tube u.1.1 u.1.2 u.2,fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem start : (endMap A 0).thenMap (segment A) = (selected A).thenMap A.inclusion :=
  Transform.ext fun _ n u => A.start u.1 u.2 n

theorem finish : (endMap A 1).thenMap (segment A) = (collapse A).thenMap (bottom A) :=
  Transform.ext fun _ n u => A.finish u.1 u.2 n

theorem inclusion_mono : CategoryTheory.Mono (transform A.inclusion) :=
  (mono_iff _).mpr A.mono

theorem endpoints {x : C.Obj} {n : ℕ} (u v : ((upper A).obj x).obj n)
    (i j : Fin 2) (p : ((endMap A i).val x).app u = ((endMap A j).val x).app v) :
    i = j ∧ u = v :=
  ⟨Fin.ext (congrArg (fun s : ((tube A).obj x).obj n => s.2.last) p),congrArg Prod.fst p⟩

end Cylinders
end
end WeakUnits.Geometry.Sites
