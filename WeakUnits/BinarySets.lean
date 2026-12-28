module
public import WeakUnits.BinaryOperations

@[expose] public section

variable {width : Nat}

/-! # The bijection test at the last pair of layers -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)


namespace Binary
open Assembly (pairMarks)
variable {B C R : Type} {d : Nat} {S : Signature B d width} {T : Signature C d width} {U : Signature R d width}
    {a : B} {b : C} {z : R}
    {M : System S (site 0)} {L : System T (site 0)} {P : System U (site 0)}
    {D : FamilyOf M} {E : FamilyOf L} {F : FamilyOf P}


theorem discrete_pair (D : FamilyOf M) (E : FamilyOf L) (a : B) (b : C) (t) :
    HEquiv ((insert (pairMarks (D a) (E b))).val t) := by
  have x := Pasting.Coordinates.onBase_equiv (ground_equivalence D a t) ((L.space b).obj t)
  have y := Pasting.Coordinates.onBase_equiv (ground_equivalence E b t) ((realize (D a)).obj t)
  have c := (x.comp (.of_iso (Pasting.Translation.exchange _ _))).comp
    (y.comp (.of_iso (Pasting.Translation.exchange _ _)))
  apply HEquiv.cancel_right ((SelectorZero.pair D E a b).pair t)
  have r : ((insert (pairMarks (D a) (E b))).val t).thenMap
      (Pasting.Coordinates.joint ((send (Selector.first (D a) (E b))).val t)
        ((send (Selector.second (D a) (E b))).val t)) = ((insert (D a)).prod (insert (E b))).val t := by
    apply Pasting.Map.ext
    intro m v
    exact Prod.ext (congrArg (fun f => (Mor.val f t).app (m := m) v)
        (Realization.natural (Selector.first (D a) (E b))))
      (congrArg (fun f => (Mor.val f t).app (m := m) v)
        (Realization.natural (Selector.second (D a) (E b))))
  exact (congrArg HEquiv r).mpr c

def zeroMap (D : FamilyOf M) (E : FamilyOf L) (F : FamilyOf P)
    (w : Op M a L b P z) : Marking.Hom (pairMarks (D a) (E b)) (F z) where
  map :=
    { val t := Pasting.onDiscrete (fun v : (M.atShape t).X a × (L.atShape t).X b => w t v.1 v.2)
      natural := by
        rintro x y m g h ⟨r,s⟩
        cases x
        cases y
        cases g
        exact ((congrArg (fun x => w _ x _) (M.unit r)).trans (congrArg (w _ r) (L.unit s))).trans (P.unit _).symm }
  keep j := Fin.elim0 j

theorem ground (D : FamilyOf M) (E : FamilyOf L) (F : FamilyOf P)
    (w : Op M a L b P z) :
    Effective D E F w ↔
      Function.Injective (fun v : value M a × value L b => w (theta 0).pt v.1 v.2) ∧
      Function.Surjective (fun v : value M a × value L b => w (theta 0).pt v.1 v.2) := by
  let f := zeroMap D E F w
  have cf : Computes f w := fun _ _ _ => rfl
  rw [← cf.iff]
  have k := Pasting.test_discrete ((send f).val (theta 0).pt)
    (fun v : value M a × value L b => w (theta 0).pt v.1 v.2)
    (object_kan (Realization.complete _).fibrant.injective _)
    (discrete_pair D E a b _) (ground_equivalence F z _)
    (fun t => congrArg _ (congrArg (fun g : Mor ((M.space a).prod (L.space b))
        (restrict (site 0) (realize (F z))) => (Mor.val g (theta 0).pt).app (m := 0) t)
      (Realization.natural f)))
  exact ⟨fun h => k.mp (h _),fun h => by rintro ⟨⟩; exact k.mpr h⟩

end Binary

end Native.Labels
end
end WeakUnits.Cells
