module
public import WeakUnits.InternalThreeAttachments
public import WeakUnits.FreeAntichains

@[expose] public section

/-! # Testing extensions of strict two-categories on the common site -/
namespace WeakUnits.StrictTower.Globes.Planes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Rewriting.Computad
noncomputable section
abbrev Two := strict 2
abbrev test := (shapes 2).raised.raised
variable {A B : Two.Obj} {I : Type} {R : Rewriting.Rules}
    {Z : Rewriting.Three R} {D : Rewriting.Computad Z}

theorem faithful {p q : Two.Hom A B} (e : test.map p = test.map q) : p = q :=
  Tests.raised_faithful (density 2)
    (Reduction.pull_injective (Reduction.inclusion 3) e)

theorem full (p : NatMap (test.nerve A) (test.nerve B)) :
    ∃ f : Two.Hom A B, test.map f = p := by
  let q : NatMap (((shapes 2).raised.nerve A).pull (Reduction.top 3).r)
    (((shapes 2).raised.nerve B).pull (Reduction.top 3).r) := p
  obtain ⟨f,e⟩ := Tests.raised_full (density 2) (Reduction.descend (Reduction.inclusion 3) q)
  exact ⟨f,(congrArg (fun m => NatMap.pull m (Reduction.top 3).r) e).trans
    (Reduction.pull_descend (Reduction.inclusion 3) q)⟩

theorem segal (T : Two.Obj) : StrictSegal (Support.thetaSystem 4) (test.nerve T) :=
  Reduction.raise_strict (Reduction.raise_strict ((density 2).strict T))

theorem adjoin {x y : (theta 4).Obj} {d : GlobeFaces (Support.thetaSystem 4) x y}
    {m : Two.Hom A B} {t : I → Two.Hom (test.shape y) B}
    {b : I → Bool → Two.Hom (test.shape x) A}
    (h : GlobularTest.Free d (test.map m) t b) : test.Adjoins d m t b := by
  refine ⟨h.sides,?_⟩
  intro T p a side
  obtain ⟨q,e,u,one⟩ := (GlobularTest.free_iff.mp h).universal (segal T) (test.map p) a side
  obtain ⟨f,rfl⟩ := full q
  refine ⟨f,faithful ((test.map_mul m f).symm.trans e),u,?_⟩
  intro g l b'
  exact faithful (one (test.map g) ((test.map_mul _ _).trans (congrArg test.map l)) b')

theorem point_face (e : Bool) :
    (Reduction.top 2).r.map ((Reduction.top 3).r.map (faces₁.face e)) = face 2 0 e := by
  cases e <;> exact point_one rfl

theorem edge_face (e : Bool) :
    (Reduction.top 2).r.map ((Reduction.top 3).r.map (faces₂.face e)) = face 2 1 e := by
  cases e <;> exact Hom.ext rfl (fun _ _ _ _ => point_one rfl)

def edgeData : FaceData test faces₁ (cells 2 0) (cells 2 1) (side 2 0) where
  lower := (globular 2 0).coordinates
  upper := (globular 2 1).coordinates
  face := by
    intro T e f
    exact (congrArg (fun u => (globular 2 0).read (Two.mul ((description 2).on u) f))
      (point_face e)).trans (side_read 2 0 e f)

def boxData : FaceData test faces₂ (cells 2 1) (cells 2 2) (side 2 1) where
  lower := (globular 2 1).coordinates
  upper := (globular 2 2).coordinates
  face := by
    intro T e f
    exact (congrArg (fun u => (globular 2 1).read (Two.mul ((description 2).on u) f))
      (edge_face e)).trans (side_read 2 1 e f)

end
end WeakUnits.StrictTower.Globes.Planes
