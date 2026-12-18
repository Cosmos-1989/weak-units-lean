module
public import WeakUnits.MarkedVertices
public import WeakUnits.IndexedSpaces

@[expose] public section

/-! # Arbitrary products of Kan complexes detect equality of components coordinatewise -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Families
open Arc (Rel atEnd)
variable {I : Type} {E : I → Simp}

theorem lift_eq (k : KanObject L) {x y : L.obj 0} (e : L.cls x = L.cls y) :
    ∃ z : L.obj 1, atEnd z 0 = x ∧ atEnd z 1 = y := by
  let p : Map L (discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
  have j : Components.Path L.edges x y := Quotient.exact e
  have r : Rel p x y :=
    j.map id (by
      rintro _ _ ⟨u,rfl,rfl⟩
      exact ⟨u,rfl,rfl,(),rfl⟩)
  have b : KanFibration p := by
    intro U A B i w a b _
    obtain ⟨s,f⟩ := k i w a
    exact ⟨s,f,PartialMap.ext fun _ _ => Subsingleton.elim (α := Unit) _ _⟩
  obtain ⟨t,l,h,_⟩ := r.compress b
  exact ⟨t,l,h⟩

theorem equal (k : ∀ i, KanObject (E i)) {x y : (pi E).obj 0}
    (e : ∀ i, (E i).cls (x i) = (E i).cls (y i)) : (pi E).cls x = (pi E).cls y := by
  have h (i : I) := lift_eq (k i) (e i)
  let z : (pi E).obj 1 := fun i => (h i).choose
  exact Quotient.sound (Components.Path.step
    ⟨z,funext fun i => (h i).choose_spec.1,funext fun i => (h i).choose_spec.2⟩)

end Families
end WeakUnits.Pasting
