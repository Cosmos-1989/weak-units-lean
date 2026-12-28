module
public import WeakUnits.BoundedLifts

@[expose] public section

/-! # A small generating family for injective fibrancy of large diagrams -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

variable {i : Fin 2} {U : Part B}

def Cylinders (f : Hom X Y) (i : Fin 2) := ∀ t : Panel n, Lift (tube t.part i) f

theorem data_ready (h : Cylinders f i) (d : Data B f i) : Ready d.test := by
  intro c s A v r
  obtain ⟨l,a,b⟩ := (d.pull s).solve (S := A) (uncurry v)
    ((d.iff_fits ((incl A).comp s) v).mp r) (h ⟨c,A⟩)
  refine ⟨curry (A := time n) l,?_,d.curry_fits a⟩
  refine Eq.trans ?_ (abstracted v)
  exact Hom.ext fun x => Hom.ext fun y =>
    app_eq b (y.1,A.obj.res y.2.1 y.2.2 x)

theorem data_lift (h : Cylinders f i) (d : Data B f i) (g : Hom (cylinder U.obj) X)
    (l : (d.pull (incl U)).Fits g) : d.Solution g := by
  obtain ⟨t,e,m⟩ := (data_ready h d).extend U (curry (A := time n) g) (d.curry_fits l)
  refine ⟨uncurry t,(d.iff_fits (Hom.id B) t).mp m,?_⟩
  refine Eq.trans ?_ (applied (A := time n) g)
  exact Hom.ext fun x => app_eq (app_eq e x.2) (x.1,Op.ident _,Delta.ident _)

theorem cylinder_lift (h : Cylinders f i) (U : Part B) : Lift (tube U i) f := by
  intro a b e
  let x : Hom B (tube U i).obj :=
    ⟨fun z => ⟨(atTime i _,z),.inr rfl⟩,fun _ _ _ => rfl⟩
  let y : Hom (cylinder U.obj) (tube U i).obj :=
    ⟨fun z => ⟨(z.1,z.2.val),.inl z.2.property⟩,fun _ _ _ => rfl⟩
  let d : Data B f i := ⟨x.comp a,b,congrArg (Hom.comp x) e⟩
  obtain ⟨l,⟨m,k⟩,j⟩ := data_lift h d (U := U) (y.comp a) ⟨rfl,congrArg (Hom.comp y) e⟩
  refine ⟨l,Hom.ext ?_,k⟩
  rintro p k ⟨⟨t,z⟩,v⟩
  change U.has z ∨ t = atTime i k at v
  rcases v with v|rfl
  · exact app_eq j (t,⟨z,v⟩)
  exact app_eq m z

theorem fibre_iff : FibreMap f ↔ ∀ i, Cylinders f i := by
  refine ⟨fun h i t => h.lift t.part i,?_⟩
  rintro h _ ⟨B,U,i,rfl⟩
  exact cylinder_lift (h i) U

theorem fibrant_iff (X : Space.{u} n) :
    Fibrant X ↔ ∀ i (t : Panel n), Extends (tube t.part i) X := by
  refine ⟨fun h i t => h.tube _ _,fun h => fibre_iff.mpr ?_⟩
  intro i t a b _
  obtain ⟨v,e⟩ := h i t a
  exact ⟨v,e,Hom.ext fun _ => rfl⟩

end
end WeakUnits.Rezk.Kan.Basis
