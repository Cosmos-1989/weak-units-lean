module
public import WeakUnits.AllStringOperators

@[expose] public section

/-! # Functorial change of the centre and the split presheaf -/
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

def Globular (X : Pre (delta C)) := Fixed.Globular (rows X)

theorem globular_iff (a : Transform X Y) (w : Theory.Pointwise a) :
    Globular X ↔ Globular Y :=
  forall_congr' fun x => Prolong.Full.InnerIndex.action_iff
    (laneMap a 0) (fun _ => w _) (C.last x)

structure Reduced (X : Pre (delta C)) : Prop where
  fibrant : InjectiveFibrant X
  zero : Globular X

namespace Split

def map (f : Transform X Y) : Transform (obj X) (obj Y) where
  val i :=
    { app := fun t => ⟨(f.val i).app t.fst,Map.app (f.val (0,C.pt)) ∘ t.snd,
        (Tuple.coords_square f i.2 t.fst).trans
          ((congrArg (Tuple.atPoints f i.2 i.1).app t.meet).trans
            (funext fun j => (laneMap f 0).natural (C.last i.2) (t.snd j)))⟩
      natural := fun u t => Pasting.Fork.Pair.ext ((f.val i).natural u t.fst)
        (funext fun j => (f.val (0,C.pt)).natural u (t.snd j)) }
  natural a t := Pasting.Fork.Pair.ext (f.natural a t.fst) rfl

theorem map_forget (f : Transform X Y) :
    (map f).thenMap (forget Y) = (forget X).thenMap f := rfl

def send (s : InjectiveFibrant X) (t : InjectiveFibrant Y) (f : Transform X Y) :
    (family s).Hom (family t) :=
  ⟨f.val (0,C.pt),map f,rfl⟩

theorem map_iff (s : Reduced X) (t : Reduced Y) (f : Transform X Y) :
    Theory.Pointwise (map f) ↔ Theory.Pointwise f := by
  apply forall_congr'
  intro i
  have l := pointwise s.fibrant s.zero i
  have r := pointwise t.fibrant t.zero i
  exact ⟨fun h => HEquiv.cancel_left l (h.comp r),
    fun h => HEquiv.cancel_right r (l.comp h)⟩

theorem send_iff (s : Reduced X) (t : Reduced Y) (f : Transform X Y) :
    Family.Weak (send s.fibrant t.fibrant f) ↔ Theory.Pointwise f :=
  (based_total (based s.fibrant) (based t.fibrant) _).trans (map_iff s t f)

end Split

end
end WeakUnits.Theta.Positive.Rect.Algebra
