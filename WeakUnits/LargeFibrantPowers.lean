module
public import WeakUnits.VerticalMapping

@[expose] public section

/-! # Fibrancy of large powers and of the mapping simplicial sets -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}
    {f : Hom A B} {g : Hom B C}

theorem FibreMap.large (e : FibreMap f) (U : Part C) (i : Fin 2) : Lift (tube U i) f := by
  intro a b h
  let x : Hom C (tube U i).obj :=
    ⟨fun y => ⟨(atTime i _,y),.inr rfl⟩,fun _ _ _ => rfl⟩
  let y : Hom (cylinder U.obj) (tube U i).obj :=
    ⟨fun z => ⟨(z.1,z.2.val),.inl z.2.property⟩,fun _ _ _ => rfl⟩
  let d : Data C f i := ⟨x.comp a,b,congrArg (Hom.comp x) h⟩
  obtain ⟨l,⟨m,k⟩,j⟩ := d.lift e (S := U) (y.comp a) ⟨rfl,congrArg (Hom.comp y) h⟩
  refine ⟨l,Hom.ext ?_,k⟩
  rintro p k ⟨⟨t,z⟩,v⟩
  change U.has z ∨ t = atTime i k at v
  rcases v with v|rfl
  · exact app_eq j (t,⟨z,v⟩)
  exact app_eq m z

theorem Fibrant.tube_large (k : Fibrant C) (U : Part A) (i) :
    Extends (Kan.tube U i) C := by
  intro g
  obtain ⟨h,e,_⟩ := k.large U i g (endMap _) rfl
  exact ⟨h,e⟩

theorem Fibrant.pre_large (k : Fibrant C) (U : Part A) :
    FibreMap (Kan.pre (incl U) C) := by
  rintro _ ⟨B,V,i,rfl⟩
  apply box_lift
  intro g
  let v : Hom (Kan.tube (Kan.box U V) i).obj (Kan.box U (Kan.tube V i)).obj :=
    ⟨fun x => ⟨(swap A B).app x.val,or_assoc.mp x.property⟩,fun _ _ _ => rfl⟩
  obtain ⟨h,e⟩ := k.tube_large (Kan.box U V) i (v.comp g)
  exact ⟨(unswap A B).comp h,Hom.ext fun x => app_eq e ⟨(unswap A B).app x.val,
    or_assoc.mpr x.property⟩⟩

theorem Fibrant.exponential (k : Fibrant C) (A : Space.{u} n) : Fibrant (power A C) := by
  rintro _ ⟨B,V,i,rfl⟩ a b _
  let h : Hom (cylinder B) (power (empty A).obj C) :=
    curry ⟨fun t => False.elim t.1.property,fun _ _ t => False.elim t.1.property⟩
  obtain ⟨v,e,_⟩ := (k.pre_large (empty A)).lift V i a h
    (Hom.ext fun _ => Hom.ext fun t => False.elim t.1.property)
  exact ⟨v,e,Hom.ext fun _ => rfl⟩

theorem FibreMap.zero (k : FibreMap f) : FibreMap (zeroMap f) := by
  rintro _ ⟨B,V,i,rfl⟩
  exact side_lift (U := tube V i) (k.lift (side n V) i)

theorem Fibrant.mapSpace (k : Fibrant C) (A : Space.{u} n) :
    Fibrant (MapSpace A C) :=
  FibreMap.zero (k.exponential A)

theorem Fibrant.restriction (k : Fibrant C) (U : Part A) :
    FibreMap (restrict (incl U) C) :=
  (k.pre_large U).zero

end
end WeakUnits.Rezk.Kan
