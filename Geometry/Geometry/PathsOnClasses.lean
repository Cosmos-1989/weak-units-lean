module
public import Geometry.WalkingIsomorphism
public import Geometry.ClassNaturality
public import WeakUnits.WalkingClasses

@[expose] public section

/-! # Homotopies between maps to fibrant simplicial spaces induce natural isomorphisms -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace Ho
variable {m n k : ℕ} {X Y Z : Space.{1} 1}
open Large (simplex delta)

open Transfer (dobj)
open SSet (Edge HomotopyCategory)
open SSet.HomotopyCategory (homMk)

open MG.WalkingPath (mark mark_res mark_constant)
open MonoidalCategory
open SimplicialHo (interval)

def decorate (X : Space.{1} 1) :
    interval ⊗ classes X ⟶ classes (prod CSS.walking X) where
  app j := ↾fun x => mark X (p := (j.unop.len,())) x.1.down x.2
  naturality i j b := by
    apply ConcreteCategory.hom_ext
    intro t
    exact mark_res (X := X) (q := (i.unop.len,())) (p := (j.unop.len,()))
      t.1.down (delta b.unop,()) t.2

theorem atBit_decorate (X : Space.{1} 1) (i : Fin 2) :
    SimplicialHo.atBit (classes X) i ≫ decorate X =
      onClasses (MG.WalkingPath.atBit X i) := by
  apply SSet.hom_ext
  intro j
  exact ConcreteCategory.hom_ext _ _ fun x => mark_constant (X := X) (p := (j.unop.len,())) i x

theorem atBit_family (w : Tamsamani.Hom (prod CSS.walking X) Y) (i : Fin 2) :
    SimplicialHo.atBit (classes X) i ≫ decorate X ≫ onClasses w =
      onClasses ((MG.WalkingPath.atBit X i).comp w) := by
  rw [← Category.assoc,atBit_decorate,onClasses_comp]

theorem path_iso {f g : Tamsamani.Hom X Y} (d : Fibrant Y) (h : Homotopic f g) :
    Nonempty (action f ≅ action g) := by
  induction h with
  | edge t =>
    obtain ⟨w,e⟩ := MG.WalkingPath.extend d t
    have k := SimplicialHo.through (decorate X ≫ onClasses w) 0 1
    rw [atBit_family,atBit_family,e,e] at k
    exact ⟨k⟩
  | refl _ => exact ⟨Iso.refl _⟩
  | symm _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ ih j => exact ⟨ih.some ≪≫ j.some⟩

theorem action_id (X : Space.{1} 1) : action (Tamsamani.Hom.id X) = 𝟭 _ := by
  unfold action
  rw [onClasses_id,SimplicialHo.map_id]

theorem action_comp (f : Tamsamani.Hom X Y) (g : Tamsamani.Hom Y Z) :
    action (f.comp g) = action f ⋙ action g := by
  unfold action
  rw [onClasses_comp,SimplicialHo.map_comp]

def pair {f : Tamsamani.Hom X Y} {g : Tamsamani.Hom Y X}
    (d : Fibrant X) (e : Fibrant Y)
    (l : Homotopic (Tamsamani.Hom.id X) (f.comp g))
    (r : Homotopic (Tamsamani.Hom.id Y) (g.comp f)) : category X ≌ category Y :=
  CategoryTheory.Equivalence.mk (action f) (action g)
    (eqToIso (action_id X).symm ≪≫ (path_iso d l).some ≪≫ eqToIso (action_comp f g))
    (eqToIso (action_comp g f).symm ≪≫ (path_iso e r).some.symm ≪≫ eqToIso (action_id Y))

end Ho
end
end WeakUnits.Geometry.Bisimplicial
