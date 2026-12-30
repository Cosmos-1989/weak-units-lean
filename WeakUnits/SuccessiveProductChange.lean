module
public import WeakUnits.EnrichedProductChoice
public import WeakUnits.RecursiveAssignments

@[expose] public section

/-! # Changing both factors of a product comparison by equivalences -/
namespace WeakUnits.Cells.Native.Enrichment.SuccessiveActions
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow Display)
open Cells.Native.Globular.Products (binary first second)
open Cells.Native.Globular.Realized (Chosen Assigned ByLabels entry)
open Realization (Pointwise)
open RealizedProduct (Same Inverse together)
open Pasting (HEquiv)
noncomputable section
variable {n : Nat} {P : Chosen n} {M : Assigned P} (h : ByLabels M)
    {X Y Z : Model n}
section
variable {C : Theta.Cat} {A B A' B' : Pre C} {a : Transform A A'} {b : Transform B B'}

def binaryInverse (i : Inverse a) (j : Inverse b) : Inverse (together a b) where
  map := together i.map j.map
  left := by
    have u : Same (a.thenMap i.map) (Transform.id _) := i.left
    have v : Same (b.thenMap j.map) (Transform.id _) := j.left
    exact (u.pre (A.fst B)).pair (v.pre (A.snd B))
  right := by
    have u : Same (i.map.thenMap a) (Transform.id _) := i.right
    have v : Same (j.map.thenMap b) (Transform.id _) := j.right
    exact (u.pre (A'.fst B')).pair (v.pre (A'.snd B'))

theorem test_square {u : Transform A B} {v : Transform A' B'}
    (w : ∀ t, HEquiv (a.val t)) (k : ∀ t, HEquiv (b.val t)) (d : Same (u.thenMap b) (a.thenMap v)) :
    (∀ t, HEquiv (u.val t)) ↔ (∀ t, HEquiv (v.val t)) := by
  have r := Rect.Direct.component (p := u.thenMap b) (q := a.thenMap v) d
  exact ⟨fun e t => HEquiv.cancel_left (w t)
    (HEquiv.transport (r t) ((e t).comp (k t))),
    fun e t => HEquiv.cancel_right (k t) (HEquiv.transport (r t).symm ((w t).comp (e t)))⟩
end

def reverse (P : Chosen n) (X : Model n) : Inverse (P X).compare :=
  RealizedProduct.inverse (Realization.complete _).fibrant.injective
    (P X).complete.fibrant.injective (P X).weak

theorem both (P : Chosen n) (X Y : Model n) :
    Pointwise (together (P X).compare (P Y).compare) :=
  Tower.Tensor.Coherent.pointwise (binaryInverse (reverse P X) (reverse P Y))

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
