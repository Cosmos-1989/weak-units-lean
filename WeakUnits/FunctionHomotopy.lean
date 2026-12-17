module
public import WeakUnits.FunctionFibrations
public import WeakUnits.KanEquivalence

@[expose] public section

/-! # Homotopy invariance of function complexes and the lifting test for a monic equivalence -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Functions
variable {a b : Map X Y}

def path (H : Homotopy a b) (Z : Simp) : Homotopy (pre a Z) (pre b Z) where
  run f t :=
    { app := fun x => f.app (H.run x.1 (x.2.comp t),x.2)
      natural := fun u x => (congrArg (fun z => f.app (z,u.comp x.2))
        (H.natural u x.1 (x.2.comp t))).trans (f.natural u (H.run x.1 (x.2.comp t),x.2)) }
  natural _ _ _ := rfl
  start f := Map.ext fun x => congrArg (fun z => f.app (z,x.2)) (H.start x.1)
  finish f := Map.ext fun x => congrArg (fun z => f.app (z,x.2)) (H.finish x.1)

theorem homotopic (H : Homotopic a b) (Z : Simp) : Homotopic (pre a Z) (pre b Z) := by
  induction H with
  | step h => exact .step (path h Z)
  | symm _ e => exact e.symm
  | trans _ _ k l => exact k.trans l

theorem equiv (e : HEquiv a) (Z : Simp) : HEquiv (pre a Z) := by
  obtain ⟨b,l,r⟩ := e
  exact ⟨pre b Z,homotopic r Z,homotopic l Z⟩

theorem weak_inclusion (k : KanObject Z) (m : ∀ n, Function.Injective (@a.app n)) (e : HEquiv a) :
    TrivialFibration (pre a Z) :=
  KanFibration.of_equivalence (kan k m) (equiv e Z)

theorem post_path (X : Simp) {f g : Map A B} (H : Homotopic f g) :
    Homotopic (post X f) (post X g) := by
  induction H with
  | step h =>
    apply Homotopic.step
    exact ⟨fun r t => ⟨fun x => h.run (r.app x) (x.2.comp t),fun u x =>
      (congrArg (fun z => h.run z ((u.comp x.2).comp t)) (r.natural u x)).trans
        (h.natural u (r.app x) (x.2.comp t))⟩,fun _ _ _ => rfl,fun _ => Map.ext fun _ => h.start _,
      fun _ => Map.ext fun _ => h.finish _⟩
  | symm _ e => exact e.symm
  | trans _ _ k l => exact k.trans l

theorem post_equiv (X : Simp) (e : HEquiv a) : HEquiv (post X a) := by
  obtain ⟨b,l,r⟩ := e
  exact ⟨post X b,post_path X l,post_path X r⟩

end Functions
end WeakUnits.Pasting
