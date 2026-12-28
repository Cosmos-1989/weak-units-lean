module
public import Geometry.TableFunctor

@[expose] public section

/-! # Normalization at the empty string and compatibility with every restriction -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Rows
open Rect.Prolong.Tables
open Family (completedAt)
variable {m l k : ℕ} (F : J → PositiveDiagram n) {q : I → I → J}
  (D : MarkedTable (Family.tags F) q)

open Realization (Pointwise)
open Pasting (HEquiv)

def normalize (q : I → I → J) (m : ℕ) (z : Names I m) :
    Transform (Realization.realize (flags (Family.tags F) q z))
      (MarkedTable.space (Family.tags F) q m z) := by
  cases m with
  | zero => exact ⟨fun _ => ⟨fun _ => (),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  | succ _ => exact Transform.id _

theorem normalize_natural (u : Face l m) (z : Names I m) :
    (Realization.send (D.cut u z)).thenMap (normalize F q l (sub z u)) =
      (normalize F q m z).thenMap (D.pull u z) := by
  cases l with
  | zero => exact Transform.ext fun _ _ _ => rfl
  | succ l =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ (Runs.size u.property))
    | succ m => exact Transform.ext fun _ _ _ => rfl

theorem normalize_weak (h : ProductCompatible (Family.tags F)) (z : Names I m) :
    Pointwise (normalize F q m z) := by
  intro t
  cases m with
  | zero =>
    let r := (fullProd (fun j => Realization.realize (Family.tags F (entry q z j)))).obj t
    let a : Pasting.Map r (Pasting.discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
    have e : HEquiv a :=
      HEquiv.of_iso ⟨a,⟨fun _ i => Fin.elim0 i,fun _ _ => funext fun i => Fin.elim0 i⟩,
        fun _ => funext fun i => Fin.elim0 i,fun _ => rfl⟩
    exact HEquiv.comp (g := a) (matched_equiv (Family.tags F) q h z t) e
  | succ m =>
    exact HEquiv.of_iso ⟨Pasting.identity _,Pasting.identity _,fun _ => rfl,fun _ => rfl⟩

def leg (q : I → I → J) (z : Names I m) :
    completedAt (terms F q m) z ⟶ simplicial (MarkedTable.space (Family.tags F) q m z) :=
  (iso (flags (Family.tags F) q z)).hom ≫ transform (normalize F q m z)

theorem leg_weak (h : ProductCompatible (Family.tags F)) (z : Names I m) :
    pointwise _ (leg F q z) :=
  Families.pointwise_comp (Families.pointwise_iso _) fun t =>
    (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv (normalize_weak F h z t.unop))

theorem leg_natural (u : Face l m) (z : Names I m) :
    (realization n).map (arrow F D u z) ≫ leg F q (sub z u) =
      leg F q z ≫ transform (D.pull u z) := by
  unfold leg
  have e : (realization n).map (arrow F D u z) ≫ (iso (flags (Family.tags F) q (sub z u))).hom =
    (iso (flags (Family.tags F) q z)).hom ≫ transform (Realization.send (D.cut u z)) :=
      MarkedCompletion.natural (D.cut u z)
  erw [← Category.assoc,e,Category.assoc,Category.assoc]
  exact congrArg (fun f => (iso (flags (Family.tags F) q z)).hom ≫ f)
    ((Skeleton.compose _ _).trans ((congrArg transform (normalize_natural F D u z)).trans
      (Skeleton.compose _ _).symm))

end Rows

end
end WeakUnits.Geometry.Sites.MarkedCompletion
