module
public import Geometry.SimplicialClosedEmbedding

@[expose] public section

/-! # Commutativity on path components and homotopy groups -/

namespace WeakUnits.Geometry.GridBoundary
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Theta.Direct.Grid Theta.Direct.Grid.Fibres
open RecognitionTest.LabelMap (weakHomotopy weak_of_equivalence)
variable {n m k : ℕ} {X Y : Pre (theta n)} {U V : Pre (product n)}

open scoped Topology Topology.Homotopy

section
variable {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace D]
  (f : C(A,B)) (g : C(C,D)) (p : C(A,C)) (q : C(B,D))

def atBase {x y : D} (n : ℕ) (h : x = y) (u : π_ (n+1) D x) : π_ (n+1) D y := h ▸ u

structure Commutes : Prop where
  maps : ∀ a, q (f a) = g (p a)
  components : ∀ x, Based.components q (Based.components f x) =
    Based.components g (Based.components p x)
  groups : ∀ (n : ℕ) (a : A) (x : π_ (n+1) A a),
    atBase n (maps a)
      (Based.actionHom (Fin (n+1)) q (f a) (Based.actionHom (Fin (n+1)) f a x)) =
      Based.actionHom (Fin (n+1)) g (p a) (Based.actionHom (Fin (n+1)) p a x)

private theorem move {f g : C(A,D)} (h : f = g) (n : ℕ) (a : A) (u : π_ (n+1) A a) :
    atBase n (congrArg (fun s : C(A,D) => s a) h) (Based.action (Fin (n+1)) f a u) =
      Based.action (Fin (n+1)) g a u := by
  subst g
  rfl

theorem commutes (h : ∀ a, q (f a) = g (p a)) : Commutes f g p q := by
  refine ⟨h,?_,?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := ZerothHomotopy.isQuotientMap_mk.surjective x
    exact congrArg ZerothHomotopy.mk (h a)
  intro n a u
  have e : q.comp f = g.comp p := ContinuousMap.ext h
  have v := move e n a u
  rw [Based.action_comp,Based.action_comp] at v
  exact v

end

end
end WeakUnits.Geometry.GridBoundary
