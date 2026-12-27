module
public import WeakUnits.LargePowerLift

@[expose] public section

/-! # Extension across a relative cell complex with parameters fixed on a subobject -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}

/-- Anodyne maps in the vertical simplicial direction are specified
    by their left lifting property. -/
def Anodyne (i : Hom A B) : Prop :=
  ∀ {X Y : Space.{1} n} {f : Hom X Y}, FibreMap f → Tree.Orthogonal i f

theorem Anodyne.extend {i : Hom A B} (h : Anodyne i) {Y : Space.{1} n}
    (k : Fibrant Y) (f : Hom A Y) : ∃ g : Hom B Y, i.comp g = f := by
  obtain ⟨g,e,_⟩ := h k f (endMap B) rfl
  exact ⟨g,e⟩

theorem Anodyne.relative {i : Hom A B} (h : Anodyne i) {Y : Space.{1} n}
    (k : Fibrant Y) {T : Space.{0} n} (U : Part T)
    (a : Hom (prod T A) Y) (b : Hom (prod U.obj B) Y)
    (e : ∀ {p k} (x : U.obj.pt p k) (t : A.pt p k), a.app (x.val,t) = b.app (x,i.app t)) :
    ∃ g : Hom (prod T B) Y,
      (∀ {p k} (x : T.pt p k) (t : A.pt p k), g.app (x,i.app t) = a.app (x,t)) ∧
      ∀ {p k} (x : U.obj.pt p k) (t : B.pt p k), g.app (x.val,t) = b.app (x,t) := by
  have m : (curry a).comp (pre (incl U) Y) = i.comp (curry b) := by
    apply Hom.ext
    intro p l t
    apply Hom.ext
    intro q j x
    refine (e x.1 (A.res x.2.1 x.2.2 t)).trans ?_
    exact congrArg b.app (Prod.ext rfl (i.nat _ _ t))
  obtain ⟨g,u,v⟩ := h (k.pre U) (curry a) (curry b) m
  refine ⟨uncurry g,fun x t => ?_,fun x t => ?_⟩
  · exact (app_eq (app_eq u t) (x,Op.ident _,Delta.ident _)).trans (app_eq (applied a) (x,t))
  exact (app_eq (app_eq v t) (x,Op.ident _,Delta.ident _)).trans (app_eq (applied b) (x,t))

theorem anodyne {X Y : Space.{1} n} (f : Hom X Y) (S : Part X) :
    Anodyne (Tree.unit Cylinder f S) :=
  fun u => Tree.lift S f u

theorem anodyne_up {X Y : Space.{1} n} (f : Hom X Y) : Anodyne (Tree.up Cylinder f) :=
  fun u => Tree.lift_up f u

theorem FibreMap.domain {X : Space.{u} n} {Y : Space.{v} n} {f : Hom X Y}
    (a : FibreMap f) (b : Fibrant Y) : Fibrant X := by
  rintro _ ⟨K,U,i,rfl⟩ h t _
  obtain ⟨d,e⟩ := b.tube U i (h.comp f)
  obtain ⟨g,l,_⟩ := a.lift U i h d e.symm
  exact ⟨g,l,Hom.ext fun _ => rfl⟩

end
end WeakUnits.Rezk.Kan
