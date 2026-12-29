module
public import WeakUnits.PlanarGeneratorTest

@[expose] public section

/-! # Existence at every stage with the wire condition imposed on the two-skeleton -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

open Rewriting.Computad
open StrictTower.Computad
open Rewriting.Computad.HorizontalScreen

variable {O E I J : Type} {A B C : Three.Obj}

namespace Internal
variable {L H T : Three.Obj}

theorem vertices_exist (O : Type) :
    ∃ D : Three.Obj, ∃ v : O → (cells 3 0).obj D, Discrete v :=
  ⟨(points O).obj,vertices (points O),discrete (points O)⟩

theorem create_paths {v : O → (cells 3 0).obj A} (h : Discrete v) (a : E → Bool → O) :
    ∃ L, ∃ l : Three.Hom A L, ∃ t : E → (cells 3 1).obj L,
      Generated (n := 3) 0 l t (fun i e => v (a i e)) := by
  obtain ⟨L,l,t,q⟩ := StrictTower.Computad.first (Discrete.model h) a
  refine ⟨L,l,fun i => (globular 3 1).read (t i),(Discrete.first_iff h).mpr ?_⟩
  have e : (fun i => (globular 3 1).name ((globular 3 1).read (t i))) = t :=
    funext fun i => (globular 3 1).name_read _
  exact e.symm ▸ q

theorem create_plane {v : O → (cells 3 0).obj A} (h : Discrete v)
    {a : E → Bool → O} {l : Three.Hom A L} {t : E → (cells 3 1).obj L}
    (q : Generated (n := 3) 0 l t (fun i e => v (a i e)))
    {b : I → Bool → (cells 3 1).obj L} (r : Positive l b) :
    ∃ H, ∃ m : Three.Hom L H, ∃ s : I → (cells 3 2).obj H,
      Generated (n := 3) 1 m s b := by
  obtain ⟨H,m,s,w⟩ := StrictTower.Computad.second
    ((Discrete.first_iff h).mp q) ((positive_iff _ _ b).mp r)
  refine ⟨H,m,fun i => (globular 3 2).read (s i),Globes.plane.mpr ?_⟩
  have e : (fun i => (globular 3 2).name ((globular 3 2).read (s i))) = s :=
    funext fun i => (globular 3 2).name_read _
  exact e.symm ▸ w

namespace Plane
variable (P : Plane) (c : J → Bool → (cells 3 2).obj P.H)

def Allowed :=
  (∀ i e, side 3 1 e P.H (c i false) = side 3 1 e P.H (c i true)) ∧ ∀ i e, P.Wires (c i e)

theorem allowed_iff : P.Allowed c ↔ Admissible P.l P.m c :=
  and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun e => (P.all_histories (c i e)).symm)

theorem create_space (w : P.Allowed c) :
    ∃ T, ∃ k : Three.Hom P.H T, ∃ u : J → (cells 3 3).obj T,
      Generated (n := 3) 2 k u c := by
  let X := P.lower.tower
  have r := (admissible_iff X.D X.l X.m c).mp ((P.allowed_iff c).mp w)
  obtain ⟨T,k,u,f⟩ := StrictTower.Computad.third X.paths X.positive X.plane r
  refine ⟨T,k,fun i => (globular 3 3).read (u i),Globes.space.mpr ?_⟩
  have e : (fun i => (globular 3 3).name ((globular 3 3).read (u i))) = u :=
    funext fun i => (globular 3 3).name_read _
  exact e.symm ▸ f

def extend {T : Three.Obj} {k : Three.Hom P.H T} {u : J → (cells 3 3).obj T}
    (w : P.Allowed c) (g : Generated (n := 3) 2 k u c) : Computad where
  toPlane := P
  J := J
  c := c
  admissible := (P.allowed_iff c).mp w
  T := T
  k := k
  u := u
  space := g

end Plane

end Internal
end
end WeakUnits.StrictTower.Globes
