module
public import WeakUnits.MapCylinder
public import WeakUnits.VerticalInclusion

@[expose] public section

/-! # Functoriality and deformation of the mapping cylinder onto its target -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace MappingCylinder
variable {f : Map X Y} {g : Map A B} {h : Map C D}

open Track

def push (a : Map X A) (b : Map Y B) (e : ∀ {n} (x : X.obj n), g.app (a.app x) = b.app (f.app x)) :
    Map (cylinder f) (cylinder g) where
  app := elim f (fun y => cap g (b.app y)) (fun x t => tube g (a.app x) t)
    (fun x => (roof _).trans (congrArg (cap g) (e x)))
  natural := by
    rintro m n u ⟨y|⟨x,t⟩⟩
    · exact congrArg (cap g) (b.natural u y)
    exact congrArg (fun z => tube g z (u.comp t)) (a.natural u x)

theorem compare {G : Simp} {a b : Map (cylinder f) G}
    (x : ∀ {n} (x : X.obj n) t, a.app (tube f x t) = b.app (tube f x t))
    (y : ∀ {n} (y : Y.obj n), a.app (cap f y) = b.app (cap f y)) : a = b := by
  apply Map.ext
  rintro n ⟨v|⟨w,t⟩⟩
  · exact y v
  exact x w t

def move (t : Arrow n 1) : At f n → At f n :=
  elim f (cap f) (fun x v => tube f x (maximum v t))
    (fun x => (congrArg (tube f x) (one_max t)).trans (roof _))

def homotopy (f : Map X Y) : Homotopy (identity _) ((project f).thenMap (endMap f)) where
  run z t := move t z
  natural := by rintro _ _ _ ⟨_|⟨_,_⟩⟩ _ <;> rfl
  start := by
    rintro n ⟨y|⟨x,t⟩⟩
    · rfl
    exact congrArg (tube f x) (max_zero t)
  finish := by
    rintro n ⟨y|⟨x,t⟩⟩
    · rfl
    exact (congrArg (tube f x) (max_one t)).trans (roof _)

theorem project_equiv (f : Map X Y) : HEquiv (project f) :=
  ⟨endMap f,.symm (.step (homotopy f)),.refl _⟩

theorem end_equiv (f : Map X Y) : HEquiv (endMap f) :=
  ⟨project f,.refl _,.symm (.step (homotopy f))⟩

theorem start_equiv (e : HEquiv f) : HEquiv (start f) :=
  HEquiv.cancel_right (project_equiv f) e

end MappingCylinder
end WeakUnits.Pasting
