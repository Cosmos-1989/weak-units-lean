module
public import WeakUnits.EnrichmentProducts
public import WeakUnits.PackingEquivalence

@[expose] public section

/-! # An associative composition by strict arrows induces a natural operation on all positive shapes -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (base binary first second pair)
open Tower.Tensor (merge project project_merge merge_project)
noncomputable section
variable {n : Nat} {X Y Z M : Model n} {t u : (theta n).Obj}
variable {O : Type} (H : O → O → Model n)
structure Operation where
  mul : ∀ x y z, Arrow (binary (H x y) (H y z)) (H x z)
  assoc : ∀ {M : Model n} {x y z w} (p : Arrow M (H x y)) (q : Arrow M (H y z))
      (r : Arrow M (H z w)),
    (pair ((pair p q).seq (mul x y z)) r).seq (mul x z w) =
      (pair p ((pair q r).seq (mul y z w))).seq (mul x y w)

variable {H} (D : Operation H) {x y z w : O}
def times (p : At (H x y) t) (q : At (H y z) t) : At (H x z) t :=
  app (D.mul x y z) (join p q)

theorem associative (p : At (H x y) t) (q : At (H y z) t) (r : At (H z w) t) :
    times D (times D p q) r = times D p (times D q r) := by
  let C := binary (H x y) (H y z)
  let A := first C (H z w)
  let B := second C (H z w)
  have e := D.assoc (A.seq (first _ _)) (A.seq (second _ _)) B
  have m := congrArg (fun f => app f (join (join p q) r)) e
  dsimp only [A,B] at m
  simp only [app_comp,app_pair,fst,snd] at m
  exact m

theorem natural (p : At (H x y) u) (q : At (H y z) u)
    (g : (theta n).hom t u) (k : (site n).has g) :
    pull g k (times D p q) = times D (pull g k p) (pull g k q) := by
  unfold times
  rw [app_natural,join_natural]

theorem marked {i : Fin n} (p : At (H x y) ((Disks.globes n).upper i))
    (q : At (H y z) ((Disks.globes n).upper i))
    (e : (Decoding.weakUnits (H x y)).has i p) (d : (Decoding.weakUnits (H y z)).has i q) :
    (Decoding.weakUnits (H x z)).has i (times D p q) :=
  app_marked _ _ (join_marked p q e d)

end
end WeakUnits.Cells.Native.Enrichment
