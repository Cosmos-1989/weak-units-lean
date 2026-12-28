module
public import Geometry.CoproductEquivalence
public import WeakUnits.FiniteTowerRecursion

@[expose] public section

/-! # Realizing the full sum of products by two natural maps in the complete target -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Rows
open Family (tuple union completedAt)
variable (F : J → PositiveDiagram n) {S : I → Type} (a : ∀ i, S i → J)

abbrev listAt (i : I) (j : S i) := F (a i j)
abbrev marked (i : I) := tuple (listAt F a i)
abbrev joint := union (marked F a)
abbrev original := (realization n).obj (joint F a)
abbrev middle := ∐ completedAt (marked F a)
abbrev values (i : I) := ∏ᶜ completedAt (listAt F a i)
abbrev target := ∐ values F a

abbrev first : middle F a ⟶ original F a := Family.fromSum (marked F a)

def second : middle F a ⟶ target F a :=
  Limits.Sigma.map (g := completedAt (marked F a)) (f := values F a)
    (fun i => Family.toProduct (listAt F a i))

theorem at_first (i : I) :
    Sigma.ι (completedAt (marked F a)) i ≫ first F a =
      (realization n).map (Family.inj (marked F a) i) :=
  Family.inject_sum _ _

theorem at_second (i : I) :
    Sigma.ι (completedAt (marked F a)) i ≫ second F a =
      Family.toProduct (listAt F a i) ≫ Sigma.ι (values F a) i :=
  Sigma.ι_map _ _

theorem target_complete : Complete (target F a) :=
  Families.sums fun _ => Family.complete_product _

theorem middle_complete : Complete (middle F a) :=
  Family.complete_sum _

theorem first_weak : pointwise _ (first F a) := Family.sum_weak _

theorem second_weak (k : Rect.Prolong.Tables.ProductCompatible (Family.tags F)) :
    pointwise _ (second F a) :=
  Families.sum_weak (X := completedAt (marked F a)) (Y := values F a)
    (fun i => Family.toProduct (listAt F a i)) (fun i => MarkedCompletion.complete (marked F a i).marking)
    (fun _ => Family.complete_product _) (fun i => (Family.power_criterion F).mp k _ (a i))

structure Comparison : Prop where
  source : Complete (original F a)
  apex : Complete (middle F a)
  ends : Complete (target F a)
  left : pointwise _ (first F a)
  right : pointwise _ (second F a)
  left_inverse : ∃ f, pointwise _ f ∧ Inverse (first F a) f
  right_inverse : ∃ g, pointwise _ g ∧ Inverse (second F a) g

theorem compare (k : Rect.Prolong.Tables.ProductCompatible (Family.tags F)) :
    Comparison F a :=
  ⟨MarkedCompletion.complete (joint F a).marking,middle_complete F a,target_complete F a,first_weak F a,
    second_weak F a k,inverse (middle_complete F a).1 (fixed _) _ (first_weak F a),
    inverse (middle_complete F a).1 (target_complete F a).1 _ (second_weak F a k)⟩

end Rows

end
end WeakUnits.Geometry.Sites.MarkedCompletion
