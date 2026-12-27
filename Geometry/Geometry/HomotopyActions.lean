module
public import Geometry.BaseChange

@[expose] public section

/-! # Functoriality of the Mathlib homotopy groups with explicit basepoints -/

namespace WeakUnits.Geometry.Based
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {N : Type*}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}
variable {Z : Type*} [TopologicalSpace Z]

def image (f : C(X,Y)) (p : Ω^ N X x) : Ω^ N Y (f x) :=
  ⟨f.comp p.val,fun t ht => congrArg f (p.property t ht)⟩

theorem image_homotopic (f : C(X,Y)) {p q : Ω^ N X x} (e : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (image f p) (image f q) := by
  obtain ⟨F⟩ := e
  exact ⟨F.compContinuousMap f⟩

def action (N : Type*) (f : C(X,Y)) (x : X) :
    HomotopyGroup N X x → HomotopyGroup N Y (f x) :=
  Quotient.map (image f) (fun _ _ h => image_homotopic f h)

theorem action_comp (N : Type*) (f : C(X,Y)) (g : C(Y,Z)) (x : X)
    (w : HomotopyGroup N X x) :
    action N (g.comp f) x w = action N g (f x) (action N f x w) := by
  induction w using Quotient.inductionOn with
  | _ p => rfl

@[simp] theorem action_id (N : Type*) (x : X) (w : HomotopyGroup N X x) :
    action N (ContinuousMap.id X) x w = w := by
  induction w using Quotient.inductionOn with
  | _ p => rfl

theorem image_trans [DecidableEq N] (i : N) (f : C(X,Y)) (p q : Ω^ N X x) :
    image f (GenLoop.transAt i p q) = GenLoop.transAt i (image f p) (image f q) := by
  ext a
  change f (if (a i : ℝ) ≤ 1 / 2 then _ else _) = if (a i : ℝ) ≤ 1 / 2 then _ else _
  split <;> rfl

theorem multiplicative [DecidableEq N] [Nonempty N] (f : C(X,Y)) (x : X)
    (a b : HomotopyGroup N X x) :
    action N f x (a * b) = action N f x a * action N f x b := by
  let i : N := Classical.arbitrary N
  induction a using Quotient.inductionOn with | _ p =>
  induction b using Quotient.inductionOn with | _ q =>
  refine (congrArg (action N f x) (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))).trans ?_
  refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i) (p := image f p) (q := image f q)).symm
  exact congrArg (fun r : Ω^ N Y (f x) => (⟦r⟧ : HomotopyGroup N Y (f x))) (image_trans i f q p)

def actionHom (N : Type*) [DecidableEq N] [Nonempty N] (f : C(X,Y)) (x : X) :
    HomotopyGroup N X x →* HomotopyGroup N Y (f x) where
  toFun := action N f x
  map_one' := rfl
  map_mul' := multiplicative f x

end
end WeakUnits.Geometry.Based
