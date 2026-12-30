module
public import Geometry.BoundaryTestChanges
public import Geometry.DiagramsOfModels

@[expose] public section

/-! # Simultaneous invariance of the fixed-boundary pullback with respect to both inputs -/
namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
open HomotopicalAlgebra SSet.modelCategoryQuillen
noncomputable section
variable {C D : Theta.Cat} {A B X Y : Full C} {K L : SSet.{0}}
    {i : Theta.Fun D C} (F : Full C)

variable {S : Support C} {d : Height S} {H : Reduction C D} (b : Basis d H)

namespace Label
variable {P Q : Label H.i} (f : P ⟶ Q)
    (a : Fibrant P.left) (k : Fibrant P.right)
    (a' : Fibrant Q.left) (k' : Fibrant Q.right)
    (u : pointwise D f.left) (v : pointwise C f.right)

include b a k a' k' u v in
theorem change_on_mapping :
    Pasting.HEquiv (extract (post F (change f))) := by
  have r := test_object F b P a k
  have s := test_object F b Q a' k'
  have t : pointwise D ((res H.i).whiskerLeft f.right) := fun x => v ((res H.i).obj x)
  exact Small.Pullbacks.invariant r.pullback s.pullback
    ((KanQuillen.criterion _).mp r.right) ((KanQuillen.criterion _).mp s.right)
    (Small.kan_iff.mp r.southwest) (Small.kan_iff.mp s.southwest)
    (Small.kan_iff.mp r.southeast) (Small.kan_iff.mp s.southeast)
    (ambient_change F f) (project_change F f) (cut_post f.right) (bottom_change F f)
    (post_equiv _ k k' v) (post_equiv _ a a' u)
    (post_equiv _ (restrict_fibrant H k) (restrict_fibrant H k') t)

end Label

theorem detects_post {p : X ⟶ Y} (j : ∀ F : Full C, Pasting.HEquiv (extract (post F p))) :
    ∃ q : Y ⟶ X, Inverse p q := by
  have r (F : Full C) : Pasting.HEquiv ((readMap p).out (read F)) := j F
  obtain ⟨t,e⟩ := (r Y).onto (Transform.id _).plain
  rw [← Transform.plain_forget t] at e
  let q := maps Y X (Transform.forget t)
  have s : ((read X).maps (read X)).cls ((readMap p).thenMap (Transform.forget t)).plain =
      ((read X).maps (read X)).cls (Transform.id _).plain :=
    (r X).one (congrArg ((readMap p).into (read Y)).components e)
  exact ⟨q,same.mpr s,same.mpr e⟩

namespace Label
variable {P Q : Label H.i} (f : P ⟶ Q)

include b in
theorem change_weak (a : Fibrant P.left) (k : Fibrant P.right)
    (a' : Fibrant Q.left) (k' : Fibrant Q.right)
    (u : pointwise D f.left) (v : pointwise C f.right) :
    pointwise C (change f) ∧ ∃ q : Q.apex ⟶ P.apex, Inverse (change f) q := by
  have e := detects_post (p := change f) fun F => change_on_mapping F b f a k a' k' u v
  exact ⟨(pointwise_iff_inverse (apex_fibrant b P a k) (apex_fibrant b Q a' k') _).mpr e,e⟩

end Label

end
end WeakUnits.Geometry.Sites.Skeleton
