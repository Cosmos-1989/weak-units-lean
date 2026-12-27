module
public import WeakUnits.PositiveClasses

@[expose] public section

/-! # Based simplicial spheres in a chosen Kan replacement -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Sphere
variable {X Y Z : Space.{1} 0} {f : Hom X Y} {g : Hom Y Z} {x : X.pt () 0}

/-- A simplex lies in the boundary precisely when it misses a vertex. -/
def rim (n : Nat) : Part (simplex (n := 0) () n) where
  has t := ∃ i, ∀ j, t.2.app j ≠ i
  stable := by
    rintro _ _ _ _ a b t ⟨i,h⟩
    exact ⟨i,fun j => h (b.app j)⟩

def base (x : X.pt () 0) (n : Nat) : Hom (rim n).obj X where
  app {_ m} _ := X.res () (Delta.drop m) x
  nat _ s _ := (X.comp () () s (Delta.drop _) x).symm

theorem base_map (x : X.pt () 0) (n : Nat) (f : Hom X Y) :
    (base x n).comp f = base (f.app x) n :=
  Hom.ext fun _ => f.nat () (Delta.drop _) x

/-- The underlying based homotopy set. At zero the boundary is empty. -/
def Pi (x : X.pt () 0) (n : Nat) :=
  Ext.classes (rim n) ((base x n).comp (eta X))

theorem induced_boundary {h : Hom (fibrant X) (fibrant Y)}
    (e : (eta X).comp h = f.comp (eta Y)) (x : X.pt () 0) (n : Nat) :
    ((base x n).comp (eta X)).comp h = (base (f.app x) n).comp (eta Y) :=
  (congrArg (Hom.comp (base x n)) e).trans
    (congrArg (fun b => Hom.comp b (eta Y)) (base_map x n f))

def map (f : Hom X Y) (x : X.pt () 0) (n : Nat) : Pi x n → Pi (f.app x) n :=
  Ext.along (induced_boundary (naturality f) x n)

theorem unique {h : Hom (fibrant X) (fibrant Y)}
    (e : (eta X).comp h = f.comp (eta Y)) (x : X.pt () 0) (n : Nat) :
    map f x n = Ext.along (induced_boundary e x n) :=
  Ext.rigid (eta_anodyne X) (isFibrant Y) ((naturality f).trans e.symm) (base x n) _ _

theorem identity (x : X.pt () 0) (n : Nat) : map (Hom.id X) x n = id := by
  rw [unique (h := Hom.id (fibrant X)) rfl]
  exact funext fun t => Quotient.inductionOn t (fun _ => rfl)

theorem compose (f : Hom X Y) (g : Hom Y Z) (x : X.pt () 0) (n : Nat) :
    map (f.comp g) x n = (map g (f.app x) n) ∘ (map f x n) := by
  have e : (eta X).comp ((realizeMap f).comp (realizeMap g)) = (f.comp g).comp (eta Z) :=
    (congrArg (fun a => Hom.comp a (realizeMap g)) (naturality f)).trans
      (congrArg (Hom.comp f) (naturality g))
  rw [unique e]
  exact funext fun t => Quotient.inductionOn t (fun _ => rfl)

theorem bijective (d : Trivial (compare f)) (x : X.pt () 0) (n : Nat) :
    Function.Injective (map f x n) ∧ Function.Surjective (map f x n) :=
  (Ext.along_iff (induced_boundary (naturality f) x n)).mpr (Ext.comparison d _ _)

end Sphere

end
end WeakUnits.Rezk.Kan
