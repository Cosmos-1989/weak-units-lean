module
public import WeakUnits.LabelledIdentityWitness

@[expose] public section

/-! # Passing from levelwise tests to Dwyer–Kan tests on both sides -/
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


open Theta.Direct.Grid (Enlargement)
open Tamsamani.Coordinates.Completion (Local)

theorem local_post {g : Transform V W} (w : Local g) (f : Transform U V) :
    Local (f.thenMap g) ↔ Local f :=
  ⟨fun h {_} k => HEquiv.cancel_left (w k) (h k),fun h {_} k => (w k).comp (h k)⟩

theorem local_pre {f : Transform U V} (w : Local f) (g : Transform V W) :
    Local (f.thenMap g) ↔ Local g :=
  ⟨fun h {_} k => HEquiv.cancel_right (w k) (h k),fun h {_} k => (h k).comp (w k)⟩

def categoryTests (n : Nat) : Enlargement (categories (Inner.complete 0 n)) where
  test {_ Y} f := Test Y.property f
  contains {X Y} {f} h := levelwise X.property Y.property f h
  pre {X Y Z} {f g} h :=
    (mapping_iff X.property Z.property _).trans
      ((local_pre (f := f) (fun {_} t => Entire.into_equiv h t.injective) g).trans
        (mapping_iff Y.property Z.property g).symm)
  post {X Y Z} {f g} h :=
    (mapping_iff X.property Z.property _).trans
      ((local_post (g := g) (fun {_} t => Entire.into_equiv h t.injective) f).trans
        (mapping_iff X.property Y.property f).symm)

def algebraTests (P : Inner C) : Enlargement (algebras P) where
  test f := Diagram.DK f
  contains {_ Y} {f} h := Diagram.weak_dk Y.property (f := f) h
  pre {_ _ _} {_ g} h := and_congr (Diagram.essential_pre g h) (Diagram.fully_pre g h)
  post {_ _ _} {f _} h := and_congr (Diagram.essential_post f h) (Diagram.fully_post f h)

abbrev algebraic (n : Nat) := (algebraTests (Inner.complete 0 n)).enlarged

theorem labels_match (n : Nat) {X Y : (categories (Inner.complete 0 n)).Obj}
    (f : (categories (Inner.complete 0 n)).Hom X Y) :
    (algebraTests (Inner.complete 0 n)).test ((algebraOf (Inner.complete 0 n)).map f) ↔
      (categoryTests n).test f :=
  and_congr Iff.rfl (forall_congr' fun z => forall_congr' fun x =>
    CategoryObject.map_iff X.property Y.property f z x)

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
