module
public import WeakUnits.InternalThreeAttachments

@[expose] public section

/-! # Identifying a free object skeleton by its actual vertices -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

open Rewriting.Computad
open StrictTower.Computad

variable {O E I J : Type} {A B C : Three.Obj}

namespace Discrete
variable {v : O → (cells 3 0).obj A} (h : Discrete v)
include h

theorem ext {f g : Three.Hom A B}
    (e : ∀ i, (cells 3 0).map f (v i) = (cells 3 0).map g (v i)) : f = g := by
  obtain ⟨_,_,k⟩ := h (fun i => (cells 3 0).map g (v i))
  exact (k f e).trans (k g (fun _ => rfl)).symm

theorem compare {w : O → (cells 3 0).obj B} (k : Discrete w) :
    ∃ u : Ordinary.Iso Three.toCategory A B, ∀ i, (cells 3 0).map u.to (v i) = w i := by
  obtain ⟨f,p,_⟩ := h w
  obtain ⟨g,q,_⟩ := k v
  refine ⟨⟨f,g,h.ext ?_,k.ext ?_⟩,p⟩
  · intro i
    exact ((cells 3 0).comp f g _).trans
      ((congrArg ((cells 3 0).map g) (p i)).trans ((q i).trans ((cells 3 0).ident _).symm))
  intro i
  exact ((cells 3 0).comp g f _).trans
    ((congrArg ((cells 3 0).map f) (q i)).trans ((p i).trans ((cells 3 0).ident _).symm))

theorem chart : ∃ e : SetIso (Site.discrete (theta 4) O) (test.nerve A),
    ∀ i, e.to.app (x := disk₀) i = (globular 3 0).name (v i) := by
  let D := points O
  obtain ⟨u,p⟩ := Discrete.compare (discrete D) h
  let e : SetIso (test.nerve D.obj) (test.nerve A) := {
    to := test.map u.to
    inv := test.map u.inv
    left := fun a => (Three.assoc a _ _).trans ((congrArg (Three.mul a) u.unit).trans (Three.right _))
    right := fun a => (Three.assoc a _ _).trans ((congrArg (Three.mul a) u.counit).trans (Three.right _)) }
  refine ⟨D.chart.trans e,fun i => ?_⟩
  exact (first.lower.post_eq (D.vertex i) u.to (first.lower.name (v i))).mpr
    ((p i).trans (first.lower.right _).symm)

def model : Points O := ⟨A,h.chart.choose⟩

theorem vertex (i : O) : h.model.vertex i = (globular 3 0).name (v i) := h.chart.choose_spec i

theorem first_iff {l : Three.Hom A B} {t : E → (cells 3 1).obj B} {a : E → Bool → O} :
    Generated (n := 3) 0 l t (fun i b => v (a i b)) ↔
      h.model.Creates l (fun i => (globular 3 1).name (t i)) a := by
  have e : (fun i b => h.model.vertex (a i b)) =
      (fun i b => (globular 3 0).name (v (a i b))) := funext fun _ => funext fun _ => h.vertex _
  unfold Points.Creates
  rw [e]
  exact paths

end Discrete

end
end WeakUnits.StrictTower.Globes
