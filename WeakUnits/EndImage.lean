module
public import WeakUnits.EndComponents

@[expose] public section

/-! # Maps of homotopy ends that identify prescribed components -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

open ComponentsOf

namespace Parts
variable (S : Parts F)

def compare : SimpIso S.diagram.hoend S.test.toSimp where
  to :=
    { app := fun f =>
        ⟨⟨fun p u h => (f.val p u h).val,fun v p u h => congrArg Subtype.val (f.natural v p u h)⟩,
          fun x => (f.val (String.const x _) (Arrow.ident _) trivial).property⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun f =>
        ⟨fun p u _ => ⟨_,S.per_item f.property p u⟩,
          fun v p u h => Subtype.ext (f.val.natural v p u h)⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

def lift (f : NatMap E F) (g : ∀ a b, Map (E.obj a b) (S.sub a b).toSimp)
    (r : ∀ a b, (g a b).thenMap (S.sub a b).incl = f.val a b) : NatMap E S.diagram where
  val := g
  natural := by
    intro a b x y n i j t
    apply Subtype.ext
    exact (congrArg (fun h => Map.app h ((E.res i j).app t)) (r a b)).trans
      ((f.natural i j t).trans (congrArg (F.res i j).app
        (congrArg (fun h => Map.app h t) (r x y).symm)))

end Parts

namespace NatMap
variable (f : NatMap E F)

def image : Parts F where
  sub a b := (f.val a b).saturation
  closed _ _ := by
    rintro _ _ _ _ e ⟨c,h⟩
    exact ⟨c,h.trans e⟩
  move := by
    rintro a b x y i j n t ⟨c,h⟩
    obtain ⟨z,rfl⟩ := (E.obj x y).quotient_onto n c
    refine ⟨(E.obj a b).quotient.app ((E.res i j).app z),?_⟩
    exact ((f.val a b).quotient_natural _).symm.trans ((congrArg (F.obj a b).quotient.app
      (f.natural i j z)).trans (((F.res i j).quotient_natural _).trans
        ((congrArg (F.res i j).components (((f.val x y).quotient_natural z).trans h)).trans
          ((F.res i j).quotient_natural t).symm)))

def part : NatMap E f.image.diagram :=
  f.image.lift f (fun a b => Degeneracy.inject (f.val a b)) (fun _ _ => rfl)

def restricted : Map E.hoend f.image.test.toSimp :=
  f.part.induce.thenMap f.image.compare.to

theorem equivalence (e : ∀ x y, KanObject (E.obj x y)) (k : ∀ x y, KanObject (F.obj x y))
    (h : ∀ x y, HEquiv (Degeneracy.inject (f.val x y))) :
    HEquiv f.restricted :=
  (f.part.equiv e (fun a b => ComponentsOf.kan (f.image.closed a b) (k _ _)) h).comp
    (.of_iso f.image.compare)

end NatMap

end Bifunctor
end WeakUnits.Bar
