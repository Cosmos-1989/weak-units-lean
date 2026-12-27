module
public import WeakUnits.RelativeCylinder

@[expose] public section

/-! # Small cylinder tests suffice for lifts in arbitrary universes -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {D : Space.{z} n}
    {f : Hom X Y} {i : Fin 2} {S : Part B}

namespace Data
variable (d : Data B f i)

def test : Condition B (power (time n) X) :=
  fun {p k} x y =>
    y.app (atTime i k,Op.ident p,Delta.ident k) = d.start.app x ∧
      ∀ t, f.app (y.app (t,Op.ident p,Delta.ident k)) = d.path.app (t,x)

theorem iff_fits (s : Hom D B) (g : Hom D (power (time n) X)) :
    (∀ {p k} (x : D.pt p k), d.test (s.app x) (g.app x)) ↔ (d.pull s).Fits (uncurry g) :=
  ⟨fun h => ⟨Hom.ext (fun x => (h x).1),Hom.ext (fun t => (h t.2).2 t.1)⟩,
    fun h {_ _} x => ⟨app_eq h.1 x,fun t => app_eq h.2 (t,x)⟩⟩

theorem curry_fits {s : Hom D B} {g : Hom (cylinder D) X} (h : (d.pull s).Fits g) :
    ∀ {p k} (x : D.pt p k), d.test (s.app x) ((curry (A := time n) g).app x) :=
  (d.iff_fits s _).mpr ((applied (A := time n) g).symm ▸ h)

theorem solvable (k : FibreMap f) : Solvable d.test := by
  intro T s A v h
  obtain ⟨l,a,b⟩ := (d.pull s).solve (S := A) (uncurry v)
    ((d.iff_fits ((incl A).comp s) v).mp h) (k.lift A i)
  refine ⟨curry (A := time n) l,?_,d.curry_fits a⟩
  refine Eq.trans ?_ (abstracted v)
  exact Hom.ext fun x => Hom.ext fun y =>
    app_eq b (y.1,A.obj.res y.2.1 y.2.2 x)

theorem lift (k : FibreMap f) (g : Hom (cylinder S.obj) X)
    (h : (d.pull (incl S)).Fits g) : d.Solution g := by
  obtain ⟨t,e,m⟩ := (d.solvable k).large S (curry (A := time n) g) (d.curry_fits h)
  refine ⟨uncurry t,(d.iff_fits (Hom.id B) t).mp m,?_⟩
  refine Eq.trans ?_ (applied (A := time n) g)
  exact Hom.ext fun x => app_eq (app_eq e x.2) (x.1,Op.ident _,Delta.ident _)

theorem plain (k : FibreMap f) : ∃ g : Hom (cylinder B) X, d.Fits g := by
  let a : Hom (cylinder (empty B).obj) X :=
    ⟨fun t => False.elim t.2.property,fun _ _ x => False.elim x.2.property⟩
  obtain ⟨v,e,_⟩ := d.lift k a
    ⟨Hom.ext fun x => False.elim x.property,Hom.ext fun x => False.elim x.2.property⟩
  exact ⟨v,e⟩
end Data

end
end WeakUnits.Rezk.Kan
