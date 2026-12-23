module
public import WeakUnits.SelectorProduct
public import WeakUnits.RealizedWeakUnits

@[expose] public section

/-! # The strict functors in the intrinsic translation test -/
namespace WeakUnits.Theta.Positive
open Site
open Disks (globes)
open Realization (realize insert send Pointwise send_comp)
open Pasting (HEquiv)
open Pasting.Translation (IsPoint Test product_test flip)
open Rect.Prolong.Tables
open Rect.Prolong.Tables.MarkedTable
open Unital.Extension.Pin (unitStep)
noncomputable section
namespace Selector
open Assembly (pairMarks)
variable {n : Nat} {I J : Type} {P : J → Space (site n)}
  {A : ∀ j, Marking (globes n) (P j)} {q : I → I → J}
  {x y z : I} {R V : Space (site n)}
  {M : Marking (globes n) R} {N : Marking (globes n) V}

def together (s : Names I 2) (f : Marking.Hom M (A (q (s 0) (s 1))))
    (g : Marking.Hom M (A (q (s 1) (s 2)))) : Marking.Hom M (flags A q s) := by
  let part : ∀ i : Fin 2, Marking.Hom M (A (entry q s i))
    | ⟨0,_⟩ => f
    | ⟨1,_⟩ => g
  exact ⟨⟨fun t => ⟨fun v i => ((part i).map.val t).app v,
    fun u v => funext fun i => ((part i).map.val t).natural u v⟩,
    fun a b v => funext fun i => (part i).map.natural a b v⟩,
    fun i v h j => (part j).keep i v h⟩

def liftPair (x y z : I) (f : Marking.Hom M (A (q x y))) (g : Marking.Hom N (A (q y z))) :
    Marking.Hom (pairMarks M N) (flags A q (triple x y z)) :=
  together (A := A) (q := q) (triple x y z) ((first M N).seq f) ((second M N).seq g)

variable (D : MarkedTable A q)

def compose (x y z : I) (f : Marking.Hom M (A (q x y))) (g : Marking.Hom N (A (q y z))) :
    Marking.Hom (pairMarks M N) (A (q x z)) :=
  ((liftPair (A := A) (q := q) x y z f g).seq (D.cut across (triple x y z))).seq
    (oneLink A q (sub (triple x y z) across))

variable (f : Marking.Hom M (A (q x y))) (g : Marking.Hom N (A (q y z)))

theorem lift_fst :
    (send (liftPair (A := A) (q := q) x y z f g)).thenMap (D.fst x y z) =
      (send (first M N)).thenMap (send f) := by
  unfold MarkedTable.fst MarkedTable.side
  rw [← send_comp, D.single]
  exact (send_comp (liftPair (A := A) (q := q) x y z f g)
    (position A q (triple x y z) 0)).symm.trans (send_comp (first M N) f)

theorem lift_snd :
    (send (liftPair (A := A) (q := q) x y z f g)).thenMap (D.snd x y z) =
      (send (second M N)).thenMap (send g) := by
  unfold MarkedTable.snd MarkedTable.side
  rw [← send_comp, D.single]
  exact (send_comp (liftPair (A := A) (q := q) x y z f g)
    (position A q (triple x y z) 1)).symm.trans (send_comp (second M N) g)

theorem lift_out :
    (send (liftPair (A := A) (q := q) x y z f g)).thenMap (D.out x y z) =
      send (compose D x y z f g) := by
  let l := liftPair (A := A) (q := q) x y z f g
  let c := D.cut across (triple x y z)
  let o := oneLink A q (sub (triple x y z) across)
  exact (congrArg (fun b => b.thenMap (send o)) (send_comp l c)).symm.trans
    (send_comp (l.seq c) o).symm

end Selector
end
end WeakUnits.Theta.Positive
