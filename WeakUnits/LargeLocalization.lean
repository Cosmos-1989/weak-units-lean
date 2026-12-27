module
public import WeakUnits.LargeFunctorial

@[expose] public section

/-! # Localization at any family of small inclusions, with all vertical parameters -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Localization
variable {G : Test n → Prop} {X Y Z D : Space.{1} n} {f : Hom X Y}

/-- A fibrant object local with respect to the specified inclusions. -/
structure Object (G : Test n → Prop) (Z : Space.{1} n) : Prop where
  fibrant : Fibrant Z
  localize : ∀ t, G t → Trivial (restrict (incl t.face) Z)

/-- The generators for the reflection consist of the vertical cylinders
    and one family of relative extension problems per test. -/
inductive Generator (G : Test n → Prop) : Test n → Prop where
  | cylinder {t} : Cylinder t → Generator G t
  | test {t} (h : G t) {T : Space.{0} 0} (V : Part T) :
      Generator G ⟨prod (vert n T) t.space,box (side n V) t.face⟩

theorem object_iff (G : Test n → Prop) (Z : Space.{1} n) :
    Object G Z ↔ Right (Generator G) (endMap Z) := by
  constructor
  · rintro d t h
    cases h with
    | cylinder c => exact d.fibrant _ c
    | test h V =>
      intro a b _
      obtain ⟨u,e⟩ := restrict_box.mp (d.localize _ h) V a
      exact ⟨u,e,Hom.ext fun _ => rfl⟩
  intro d
  refine ⟨fun t c => d t (.cylinder c),fun t h => restrict_box.mpr ?_⟩
  intro T V a
  obtain ⟨u,e,_⟩ := d _ (.test h V) a (endMap _) rfl
  exact ⟨u,e⟩

theorem Object.params (d : Object G Z) {T : Space.{0} 0} (V : Part T) :
    Right (Generator G) (pre (incl (side n V)) Z) := by
  intro t h
  cases h with
  | cylinder c => exact (d.fibrant.pre (side n V)) _ c
  | @test t h S U =>
    apply box_lift
    intro g
    let l : Hom (box (side n (box V U)) t.face).obj
        (box (side n V) (box (side n U) t.face)).obj :=
      ⟨fun x => ⟨(x.val.1.1,x.val.1.2,x.val.2),or_assoc.mp x.property⟩,fun _ _ _ => rfl⟩
    let j : Hom (prod (vert n T) (prod (vert n S) t.space))
        (prod (vert n (prod T S)) t.space) :=
      ⟨fun x => ((x.1,x.2.1),x.2.2),fun _ _ _ => rfl⟩
    obtain ⟨b,e⟩ := restrict_box.mp (d.localize _ h) (box V U) (l.comp g)
    exact ⟨j.comp b,Hom.ext fun x => app_eq e ⟨j.app x.val,or_assoc.mpr x.property⟩⟩

abbrev obj (G : Test n → Prop) (X : Space.{1} n) := Tree.fill (Generator G) X
abbrev unit (G : Test n → Prop) (X : Space.{1} n) := Tree.insert (Generator G) X
abbrev map (G : Test n → Prop) (f : Hom X Y) := Tree.map (Generator G) f

theorem isObject (G : Test n → Prop) (X : Space.{1} n) : Object G (obj G X) :=
  (object_iff _ _).mpr (Tree.right (Generator G) (endMap X) (all X))

theorem universal (X : Space.{1} n) (d : Object G Z) :
    Trivial (restrict (unit G X) Z) :=
  (restrict_criterion _ _).mpr fun V => Tree.lift_up _ (d.params V)

theorem natural (G : Test n → Prop) (f : Hom X Y) :
    (unit G X).comp (map G f) = f.comp (unit G Y) := rfl

theorem identity (G : Test n → Prop) (X : Space.{1} n) :
    map G (Hom.id X) = Hom.id _ := Tree.map_id _ _

theorem compose (G : Test n → Prop) (f : Hom X Y) (g : Hom Y Z) :
    map G (f.comp g) = (map G f).comp (map G g) :=
  Tree.map_comp _ _ _

end Localization

end
end WeakUnits.Rezk.Kan
