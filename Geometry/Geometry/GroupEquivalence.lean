module
public import Geometry.HomotopyActions
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-! # A homotopy equivalence induces isomorphisms on all positive homotopy groups -/

namespace WeakUnits.Geometry.Based
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {N : Type*} [Fintype N] [Nonempty N]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

variable {f g : C(X,Y)}

def track (H : f.Homotopy g) (x : X) : Path (f x) (g x) :=
  ⟨⟨fun t => H (t,x),H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    H.apply_zero x,H.apply_one x⟩

theorem change_along (H : f.Homotopy g) (x : X) (w : HomotopyGroup N X x) :
    baseChange N (track H x) (action N f x w) = action N g x w := by
  induction w using Quotient.inductionOn with | _ p =>
  apply Quotient.sound
  apply straight (p := image f p) (q := image g p) (track H x)
    (⟨fun z => H (z.1,p.val z.2),by fun_prop⟩)
  · intro a
    exact H.apply_zero _
  · intro a
    exact H.apply_one _
  intro t a e
  change H (t,p.val a) = H (t,x)
  rw [p.property a e]

theorem action_of_identity (N : Type*) [Fintype N] [Nonempty N] {h : C(X,X)}
    (e : h.Homotopic (ContinuousMap.id X)) (x : X) :
    Function.Bijective (action N h x) := by
  obtain ⟨H⟩ := e.symm
  have d : action N h x = (baseChange N (track H x)).toFun := by
    funext w
    have r := change_along H x w
    rw [action_id] at r
    exact r.symm
  rw [d]
  exact (baseChange N (track H x)).bijective

theorem bijective (N : Type*) [Fintype N] [Nonempty N]
    (E : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    Function.Bijective (action N E.toFun x) := by
  have l := action_of_identity N E.left_inv x
  have r := action_of_identity N E.right_inv (E.toFun x)
  constructor
  · intro a b h
    apply l.1
    rw [action_comp,action_comp,h]
  intro y
  obtain ⟨z,e⟩ := l.2 (action N E.invFun (E.toFun x) y)
  rw [action_comp] at e
  refine ⟨z,r.1 ?_⟩
  rw [action_comp,action_comp,e]

/-- The forward homomorphism is postcomposition on the actual cubical
representatives. The homotopy inverse need not preserve the chosen point. -/
def groupIso (N : Type*) [Fintype N] [Nonempty N] [DecidableEq N]
    (E : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y (E.toFun x) :=
  MulEquiv.ofBijective (actionHom N E.toFun x) (bijective N E x)

theorem groupIso_apply [DecidableEq N] (E : ContinuousMap.HomotopyEquiv X Y)
    (p : Ω^ N X x) :
    groupIso N E x ⟦p⟧ = ⟦image E.toFun p⟧ := rfl

end
end WeakUnits.Geometry.Based
