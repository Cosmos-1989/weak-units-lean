module
public import WeakUnits.InvariantEnd
public import WeakUnits.VerticalComponents

@[expose] public section

/-! # Endpoint formulation of invariance and Kan subspaces of components -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

theorem NatMap.invariant (f : NatMap E F)
    (e : ∀ x y i, TrivialFibration (PathObject.ev (E.obj x y) i))
    (k : ∀ x y i, TrivialFibration (PathObject.ev (F.obj x y) i))
    (h : ∀ x y, HEquiv (f.val x y)) : HEquiv f.induce :=
  f.equiv (fun x y => PathObject.of_lifts (e x y)) (fun x y => PathObject.of_lifts (k x y)) h

end Bifunctor
end WeakUnits.Bar

namespace WeakUnits.Pasting
variable {K L X : Simp} {U V : Sub K} {S : Sub X}

theorem ComponentsOf.kan (h : Closed S) (k : KanObject X) : KanObject S.toSimp := by
  intro K U V i w p
  obtain ⟨r,e⟩ := k i w (p.post S.incl)
  let a : Map V.toSimp X := ⟨fun t => r.val t.val t.property,fun u t => r.natural u t.val t.property⟩
  have j : ∀ {n} (t : V.toSimp.obj n), S.has (a.app t) := by
    apply detect (S := Boxes.within U V) w h
    intro n t z
    exact (congrArg S.has (val_eq e t.val z)).mpr (p.val t.val z).property
  exact ⟨⟨fun t v => ⟨_,j ⟨t,v⟩⟩,fun u t v => Subtype.ext (r.natural u t v)⟩,
    PartialMap.ext fun t v => Subtype.ext (val_eq e t v)⟩
end WeakUnits.Pasting
