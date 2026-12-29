module
public import WeakUnits.GlobularFamilyLocalization
public import WeakUnits.TupleColumns

@[expose] public section

/-! # The strict fibre of the split family is the prescribed inner presheaf on the tuple -/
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

namespace Split
variable (h : InjectiveFibrant X)

def identify (z : Tuple.Points X n) (x : C.Obj) :
    SimpIso ((Bundle.fibre (family h) z).obj x) ((Tuple.fibre X z).obj x) where
  to := Pasting.Over.map (f := Pasting.Fork.first (Tuple.coords X n x)
        (Fixed.labels (rows X) n x)) (g := Fixed.labels (rows X) n x)
    ((project X).val (n,x)) (Tuple.coords X n x) (fun t => t.meet) (x := z) rfl
  inv :=
    { app := fun {k} t => ⟨⟨t.val,(Power (centre X) n).constant z k,
        t.property.trans ((Fixed.labels (rows X) n x).natural (Arrow.drop k) z).symm⟩,rfl⟩
      natural := fun u _ => Subtype.ext
        (Pasting.Fork.Pair.ext rfl ((Power (centre X) n).constant_natural z u).symm) }
  left t := Subtype.ext (Pasting.Fork.Pair.ext rfl t.property.symm)
  right _ := Subtype.ext rfl

def out (z : Tuple.Points X n) :
    Transform (Bundle.fibre (family h) z) (Tuple.fibre X z) :=
  ⟨fun x => (identify h z x).to,fun _ _ => rfl⟩

def back (z : Tuple.Points X n) :
    Transform (Tuple.fibre X z) (Bundle.fibre (family h) z) :=
  ⟨fun x => (identify h z x).inv,fun _ _ => rfl⟩

theorem out_back (z : Tuple.Points X n) :
    (out h z).thenMap (back h z) = Transform.id _ :=
  Transform.ext fun x _ t => (identify h z x).left t

theorem back_out (z : Tuple.Points X n) :
    (back h z).thenMap (out h z) = Transform.id _ :=
  Transform.ext fun x _ t => (identify h z x).right t

theorem out_natural (k : InjectiveFibrant Y) (f : Transform X Y) (z : Tuple.Points X n) :
    (out h z).thenMap (Tuple.induced f z) =
      ((Bundle.induced (send h k f)).val z).thenMap (out k (Tuple.send f z)) := rfl

end Split

end
end WeakUnits.Theta.Positive.Rect.Algebra
