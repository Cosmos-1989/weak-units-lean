module
public import WeakUnits.RelativeAdjustment

@[expose] public section

/-! # Fibrewise lifting in the new horizontal simplices -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Rows
variable {a b c d : Nat}
variable {T : Space.{0} n} {X : Space.{v} (n+1)} {Y : Space.{w} (n+1)}
    {f : Hom X Y} {V : Part T}

def tensorMap {A : Space.{0} n} (m : Nat) (u : Hom A T) : Hom (tensor m A) (tensor m T) :=
  ⟨fun x => (x.1,u.app x.2),fun b s x => Prod.ext rfl (u.nat b.2 s x.2)⟩

theorem test (m : Nat) (V : Part T) : Lift V (level f m) ↔
    Tree.Orthogonal (tensorMap m (incl V)) f := by
  have u {a b : Hom (tensor m T) Y} (e : sample a = sample b) : a = b :=
    (realized a).symm.trans ((congrArg realize e).trans (realized b))
  constructor
  · intro h g j e
    obtain ⟨w,t,r⟩ := h (sample g) (sample j) (congrArg sample e)
    refine ⟨realize w,?_,u ?_⟩
    · exact (congrArg realize t).trans (realized g)
    exact (congrArg (fun z => Hom.comp z (level f m)) (sampled w)).trans r
  intro h g j e
  have sq : (realize g).comp f = (tensorMap m (incl V)).comp (realize j) := by
    refine (realized _).symm.trans (Eq.trans (congrArg realize ?_) (realized _))
    exact (congrArg (fun z => Hom.comp z (level f m)) (sampled g)).trans
      (e.trans (congrArg (Hom.comp (incl V)) (sampled j).symm))
  obtain ⟨w,t,r⟩ := h _ _ sq
  exact ⟨sample w,(congrArg sample t).trans (sampled g),(congrArg sample r).trans (sampled j)⟩

theorem fibre (h : FibreMap f) (m : Nat) : FibreMap (level f m) := by
  rintro _ ⟨T,V,i,rfl⟩
  apply (test _ _).mpr
  intro g j e
  let t : Part (tensor m T) :=
    ⟨fun x => V.has x.2,fun b s _ a => V.stable b.2 s a⟩
  let a : Hom (tube t i).obj (tensor m (tube V i).obj) :=
    ⟨fun x => (x.val.2.1,⟨(x.val.1,x.val.2.2),x.property⟩),fun _ _ _ => rfl⟩
  let b : Hom (cylinder (tensor m T)) (tensor m (cylinder T)) :=
    ⟨fun x => (x.2.1,x.1,x.2.2),fun _ _ _ => rfl⟩
  let c : Hom (tensor m (cylinder T)) (cylinder (tensor m T)) :=
    ⟨fun x => (x.2.1,x.1,x.2.2),fun _ _ _ => rfl⟩
  obtain ⟨w,l,r⟩ := h.lift t i (a.comp g) (b.comp j) (congrArg (Hom.comp a) e)
  exact ⟨c.comp w,Hom.ext fun x => app_eq l ⟨(x.2.val.1,x.1,x.2.val.2),x.2.property⟩,
    congrArg (Hom.comp c) r⟩

theorem frame_lift (h : FibreMap f) (r : Trivial (level f m)) (t : ∀ i, i < m → Frames f i) :
    Frames f m := by
  intro T U a b e
  let u : Hom (tensor m U.obj) (frame m U).obj :=
    ⟨fun x => ⟨(x.1,x.2.val),.inr x.2.property⟩,fun _ _ _ => rfl⟩
  obtain ⟨w,j,v⟩ := (test m U).mp (r ⟨T,U⟩ trivial) (u.comp a) b (congrArg (Hom.comp u) e)
  apply adjust h (before t (boundary_before m U)) e v
  exact Hom.ext fun x => app_eq j (x.val.val.1,⟨x.val.val.2,x.property⟩)

theorem trivial (h : FibreMap f) (k : ∀ m, Trivial (level f m)) : Trivial f := by
  apply trivial_of_frames
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih => exact frame_lift h (k m) ih

end Rows

end
end WeakUnits.Rezk.Kan
