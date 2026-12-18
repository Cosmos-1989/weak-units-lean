module
public import WeakUnits.LabeledSpine

@[expose] public section

/-! # A fully faithful map is an equivalence after fixing the object set -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace DK
open Action (hom atPair pairFor pair_iff)
open Pasting (HEquiv SimpIso Homotopy Homotopic)
open Unital (outer)
open Unital.Repetition (ground)
variable {X Y T : Pre (wreath C)} (f : Transform X Y) {S : Support C}
    {a b c : (ob X).obj 0}

open Unital.Change (chosen obj forget atV Labels)
open Pasting.Over.Fields (Record)
open Pasting.Families (pi sum)
variable {I : Type} (α : I → (ob X).obj 0) {R : Shape C}

open Pasting (PartialMap val_eq)

theorem decompose_trivial (k : SegalFibrant S.wreathSystem X) (R : Shape C) :
    TrivialFibration (decompose α R) := by
  intro K U V u a d r
  let p := (forget (chosen (X := X) α)).val R
  obtain ⟨s,t,e⟩ := (Boundary.good k (outer C)).spinal R u (a.post p) (d.post (expand α R))
    (PartialMap.ext fun z h => (spine_eq α (a.val z h)).trans
      (congrArg (expand α R).app (val_eq r z h)))
  let v : PartialMap V ((changed α).obj R) :=
    { val := fun z j => enter α (d.val z j) (s.val z j) (val_eq e z j)
      natural := fun w z j => Labels.ext (s.natural w z j)
        (fun _ _ => congrFun (congrArg Sigma.fst (d.natural w z j)) _) }
  exact ⟨v,PartialMap.ext fun z j => Labels.ext (val_eq t z j)
    (fun i l => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact congrFun (congrArg Sigma.fst (val_eq r z j).symm) l),
    PartialMap.ext fun z j => decompose_enter α (d.val z j) (s.val z j) (val_eq e z j)⟩

def change : Transform (changed α) (changed (X := Y) (sends f ∘ α)) where
  val R :=
    { app := fun t => ⟨(f.val R).app t.val,t.tag,fun i j =>
        ((points f).natural (Arrow.drop _) _).symm.trans
          ((congrArg (points f).app (t.atTag i j)).trans (f.natural _ _))⟩
      natural := fun u t => Labels.ext ((f.val R).natural u t.val) (fun _ _ => rfl) }
  natural a t := Labels.ext (f.natural a t.val) (fun _ _ => rfl)

def rowMap (R : Shape C) : Map (rows α R) (rows (X := Y) (sends f ∘ α) R) :=
  Pasting.Families.add (fun v => Pasting.Families.map (fun i =>
    (onHom f (α (v i.castSucc)) (α (v i.succ))).val (R.slot i)))

theorem natural (R : Shape C) :
    ((change f α).val R).thenMap (decompose (X := Y) (sends f ∘ α) R) =
    (decompose α R).thenMap (rowMap f α R) :=
  Pasting.Map.ext fun t => congrArg (Sigma.mk (t.tag 0)) (funext fun i =>
    Subtype.ext (f.natural (column R i) t.val).symm)
end DK
end
end Outer

end Positive
end WeakUnits.Theta
