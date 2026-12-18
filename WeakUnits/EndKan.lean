module
public import WeakUnits.InvariantFamilies
public import WeakUnits.FunctionFibrations

@[expose] public section

/-! # Kan conditions for homotopy ends of spaces and function complexes -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

def point (J : Category.{0,0}) : Bifunctor J where
  obj _ _ := discrete Unit
  res _ _ := identity _
  unit _ := rfl
  comp _ _ _ _ _ := rfl

def unique (E : Bifunctor J) : NatMap E (point J) where
  val _ _ := ⟨fun _ => (),fun _ _ => rfl⟩
  natural _ _ _ := rfl

theorem kan (k : ∀ i j, KanObject (E.obj i j)) : KanObject E.hoend := by
  have w : KanFibration (unique E).induce := by
    apply NatMap.kan
    intro i j X U V l a f _ _
    obtain ⟨s,h⟩ := k i j l a f
    exact ⟨s,h,PartialMap.ext fun _ _ => rfl⟩
  intro X U V l a f
  let z : PartialMap V (point J).hoend :=
    ⟨fun _ _ => ⟨fun _ _ _ => (),fun _ _ _ _ => rfl⟩,fun _ _ _ => rfl⟩
  obtain ⟨s,h,_⟩ := w l a f z (PartialMap.ext fun _ _ => Family.ext fun _ _ _ => rfl)
  exact ⟨s,h⟩

end Bifunctor
end WeakUnits.Bar

namespace WeakUnits.Pasting
open Theta (times)

theorem Functions.object {X Y : Simp} (k : KanObject Y) : KanObject (functions X Y) := by
  let i := (empty X).incl
  have g : KanFibration (pre i Y) := kan (f := i) k (fun _ _ _ h => Subtype.ext h)
  intro K U V u a f
  have un {n} (x y : (functions (empty X).toSimp Y).obj n) : x = y :=
    Map.ext fun t => False.elim t.1.property
  let z : PartialMap V (functions (empty X).toSimp Y) :=
    ⟨fun _ _ => ⟨fun t => False.elim t.1.property,fun _ t => False.elim t.1.property⟩,
     fun _ _ _ => un _ _⟩
  obtain ⟨s,h,_⟩ := g u a f z (PartialMap.ext fun _ _ => un _ _)
  exact ⟨s,h⟩

end WeakUnits.Pasting
