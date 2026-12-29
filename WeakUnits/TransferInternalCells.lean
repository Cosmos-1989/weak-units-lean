module
public import WeakUnits.InternalAdjoining

@[expose] public section

/-! # Equivalence of cell and globe-map extension problems -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}
variable {I : Type} {P : Tests V n}

namespace FaceData
variable {d : GlobeFaces (Support.thetaSystem n) x y}
    {boundary : Bool → ∀ X, G.obj X → F.obj X}
    (R : FaceData P d F G boundary)
    {l : V.Hom X Y} {t : I → V.Hom (P.shape y) Y} {a : I → Bool → V.Hom (P.shape x) X}

theorem match_iff (e : Bool) (s : V.Hom (P.shape y) Y) (u : V.Hom (P.shape x) X) (l : V.Hom X Y) :
    V.mul (P.on (d.face e)) s = V.mul u l ↔
      boundary e Y (R.upper.read s) = F.map l (R.lower.read u) :=
  ⟨fun h => (R.face _ _).symm.trans ((congrArg R.lower.read h).trans (R.lower.post _ _)),
    fun h => R.lower.inject ((R.face _ _).trans (h.trans (R.lower.post _ _).symm))⟩

theorem forward (w : P.Adjoins d l t a) :
    Generates F G boundary l (fun i => R.upper.read (t i)) (fun i b => R.lower.read (a i b)) := by
  refine ⟨fun i b => (R.match_iff _ _ _ _).mp (w.sides i b),?_⟩
  intro T p u h
  obtain ⟨q,e,k,m⟩ := w.universal p (fun i => R.upper.name (u i)) (fun i b =>
    (R.match_iff _ _ _ _).mpr ((congrArg (boundary b T) (R.upper.right _)).trans (h i b)))
  refine ⟨q,e,fun i => ((R.upper.post_eq _ _ _).mp (k i)).trans (R.upper.right _),?_⟩
  intro r s v
  exact m r s fun i => (R.upper.post_eq _ _ _).mpr ((v i).trans (R.upper.right _).symm)

theorem backward (w : Generates F G boundary l (fun i => R.upper.read (t i))
    (fun i b => R.lower.read (a i b))) : P.Adjoins d l t a := by
  refine ⟨fun i b => (R.match_iff _ _ _ _).mpr (w.sides i b),?_⟩
  intro T p u h
  obtain ⟨q,e,k,m⟩ := w.universal p (fun i => R.upper.read (u i))
    fun i b => (R.match_iff _ _ _ _).mp (h i b)
  exact ⟨q,e,fun i => (R.upper.post_eq _ _ _).mpr (k i),
    fun r s v => m r s fun i => (R.upper.post_eq _ _ _).mp (v i)⟩

theorem internal_iff {s : I → G.obj Y} {b : I → Bool → F.obj X} :
    Generates F G boundary l s b ↔
      P.Adjoins d l (fun i => R.upper.name (s i)) (fun i e => R.lower.name (b i e)) := by
  have eq : (fun i => R.upper.read (R.upper.name (s i))) = s :=
    funext fun i => R.upper.right _
  have ep : (fun i e => R.lower.read (R.lower.name (b i e))) = b :=
    funext fun i => funext fun e => R.lower.right _
  constructor
  · intro h
    apply R.backward
    rwa [eq,ep]
  intro h
  have t := R.forward h
  rwa [eq,ep] at t

end FaceData
end
end WeakUnits.StrictTower.Globes
