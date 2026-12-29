module
public import WeakUnits.CompletionByTuples
public import WeakUnits.TupleProducts
public import WeakUnits.FoldedProducts
public import WeakUnits.ProductComponents

@[expose] public section

/-! # Fibrewise equivalence and component coverage for arbitrary products -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

namespace DwyerKan
open Prolong.Full (axis AxisComplete axis_transport)
open CategoryObject (values values_good morphism)
variable {P : Inner C}

open Multi (Fold Onto OnHoms)
open Multi.OuterStep (obj map η fold unit_homs unit_onto)
open OverConstant (hom_objects rows_of_homs)
variable {U V W : Pre (product (n+1))}


namespace Products
open Assembly (fullProd project gather)
variable {I : Type} {E F : I → Pre (delta C)}

def induced {E F : I → Pre C} (f : ∀ i, Transform (E i) (F i)) :
    Transform (fullProd E) (fullProd F) := gather fun i => (project E i).thenMap (f i)

theorem equiv {E F : I → Pre C} (d : ∀ i, InjectiveFibrant (E i))
    (e : ∀ i, InjectiveFibrant (F i)) {f : ∀ i, Transform (E i) (F i)}
    (h : ∀ i, Theory.Pointwise (f i)) : Theory.Pointwise (induced f) :=
  fun t => Pasting.Families.equiv (f := fun i => (f i).val t)
    (fun i => h i t) (fun i => Site.object_kan (d i) t) (fun i => Site.object_kan (e i) t)

theorem reduced (d : ∀ i, Reduced (E i)) : Reduced (fullProd E) :=
  ⟨Assembly.injective fun i => (d i).fibrant,fun t =>
    Pasting.Families.equiv (f := fun i => Fixed.constant (rows (E i)) t)
      (fun i => (d i).zero t) (fun i => Site.object_kan (d i).fibrant (0,C.pt))
      (fun i => Site.object_kan (d i).fibrant (0,t))⟩

theorem tuples (d : ∀ i, InjectiveFibrant (E i)) (e : ∀ i, InjectiveFibrant (F i))
    {f : ∀ i, Transform (E i) (F i)} (h : ∀ i, OnTuples (f i)) :
    OnTuples (induced f) := by
  intro k z t
  let u i := Tuple.send (project E i) z
  have w := equiv (fun i => Tuple.injective (d i) (u i))
    (fun i => Tuple.injective (e i) (Tuple.send (f i) (u i)))
    (f := fun i => Tuple.induced (f i) (u i)) (fun i => h i (u i))
  exact HEquiv.cancel_right (HEquiv.of_iso (Tuple.splitIso (Tuple.send (induced f) z) t))
    ((HEquiv.of_iso (Tuple.splitIso z t)).comp (w t))

theorem onto {E F : I → Pre (product (n+1))} (e : ∀ i, InjectiveFibrant (F i))
    {f : ∀ i, Transform (E i) (F i)} (h : ∀ i, Onto (f i)) : Onto (induced f) := by
  intro y
  exact ⟨fun i => (h i (y i)).choose,
    Pasting.Families.equal (E := fun i => Multi.objects (F i))
      (fun i => Site.object_kan (e i) (0,(product n).pt)) (fun i => (h i (y i)).choose_spec)⟩

end Products
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
