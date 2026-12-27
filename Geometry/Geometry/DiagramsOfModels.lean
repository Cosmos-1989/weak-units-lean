module
public import Geometry.PresheafModels
public import Geometry.TopFibres
public import WeakUnits.DirectRepresentative

@[expose] public section

/-! # Relative isomorphisms for the complete Θ and iterated Segal models -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

variable {F G H : Full C}

open Ordinary (Relative RelFun DiagramInverses)
open Theta.Positive.Rect.Multi (diagrams)
open Rezk.Kan (RelativeIso)
open ObjectProperty (homMk)
variable {P : ObjectProperty (Full C)} {p : Pre C → Prop}

open Positive.Rect (product)
open Positive.Rect.Multi (truncated)
open SSet
variable {n : ℕ}

theorem theta_description (n : ℕ) : Describes (spaces n) (truncated n).contains where
  objects F := and_congr (complete_iff F) (truncated_iff F)
  fibrant h := h.1.1

def iterated (n : ℕ) : ObjectProperty (Full (product n)) :=
  fun F => Positive.Rect.Direct.Iterated n (read F) ∧ Positive.Rect.Direct.TopDiscrete n (read F)

theorem iterated_description (n : ℕ) : Describes (iterated n) (truncated n).member where
  objects F := by
    unfold iterated
    rw [Positive.Rect.Multi.truncated_iff,Positive.Rect.Direct.iterated_iff]
    exact and_congr_right fun h => Positive.Rect.Direct.topDiscrete_iff h
  fibrant h := (fibrant_iff _).mpr ((Positive.Rect.Direct.iterated_iff _).mp h.1).injective

abbrev thetaModels (n : ℕ) := models (spaces n)
abbrev foldedModels (n : ℕ) := models (iterated n)

def component (f : F ⟶ G) : π₀ (Mapping F G) := π₀.mk (vertices F G f)

theorem same {f g : F ⟶ G} :
    component f = component g ↔
      ((read F).maps (read G)).cls (readMap f).plain =
        ((read F).maps (read G)).cls (readMap g).plain :=
  ⟨fun h => (Small.components (Mapping F G)).injective h,
    fun h => congrArg (Small.components (Mapping F G)) h⟩

def Inverse (f : F ⟶ G) (g : G ⟶ F) : Prop :=
  component (f ≫ g) = component (𝟙 F) ∧ component (g ≫ f) = component (𝟙 G)

theorem inverse (h : Fibrant F) (k : Fibrant G) (f : F ⟶ G) (w : pointwise C f) :
    ∃ g : G ⟶ F, pointwise C g ∧ Inverse f g := by
  obtain ⟨g,a,l,r⟩ := Positive.Rect.Direct.inverse ((fibrant_iff _).mp h)
    ((fibrant_iff _).mp k) ((pointwise_fibrant f h k).mp w)
  exact ⟨maps _ _ g,(pointwise_fibrant _ k h).mpr a,same.mpr l,same.mpr r⟩

theorem Inverse.pointwise {f : F ⟶ G} {g : G ⟶ F} (h : Inverse f g) :
    Sites.pointwise C f := by
  apply (pointwise_iff _).mpr
  intro i
  exact (Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_equiv
    ⟨(readMap g).val i,Positive.Rect.Direct.component
      (p := (readMap f).thenMap (readMap g)) (q := Transform.id _) (same.mp h.1) i,
      Positive.Rect.Direct.component
      (p := (readMap g).thenMap (readMap f)) (q := Transform.id _) (same.mp h.2) i⟩)

theorem pointwise_iff_inverse (h : Fibrant F) (k : Fibrant G) (f : F ⟶ G) :
    pointwise C f ↔ ∃ g : G ⟶ F, Inverse f g :=
  ⟨fun w => let ⟨g,_,t⟩ := inverse h k f w; ⟨g,t⟩,fun ⟨_,t⟩ => t.pointwise⟩

end Sites

end
end WeakUnits.Geometry
