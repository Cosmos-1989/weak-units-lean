module
public import WeakUnits.FamilyPaths

@[expose] public section

/-! # Restricting a family and its endpoint maps to all proper factors of one term -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)
open Bar
namespace Range
variable (R : Range P) {Y : Pre (siteCat n)}
    (e : Fin 2 → (space (sections R.right) Y).obj 0)

/-- The induction hypothesis on just the proper factors of w. Its base
    consists of those initial cells that occur as factors, plus all
    lower-dimensional data. -/
def before (w : R.New) : Range P where
  start u := R.start u ∧ Factor P u w.val
  stop := (R.stage w).old
  left := fun _ _ f h => ⟨R.left f h.1,prepend f h.2⟩
  right := (R.stage w).closed
  le := fun _ h => h.2
  wf := InvImage.wf (fun v : {u : Cell P // Factor P u w.val ∧ ¬ (R.start u ∧ Factor P u w.val)} =>
     (⟨v.val,R.right.down v.property.1 w.property.1,
    fun h => v.property.2 ⟨h,v.property.1⟩⟩ : R.New)) R.wf

def earlier (w : R.New) (v : (R.before w).New) : R.New :=
  ⟨v.val,R.right.down v.property.1 w.property.1,fun h => v.property.2 ⟨h,v.property.1⟩⟩

theorem earlier_lt (w : R.New) (v : (R.before w).New) :
    R.order.factor (R.earlier w v) w := v.property.1

abbrev inside (w : R.New) : Below (sections (R.before w).right) (sections R.right) :=
  Below.trans (R.filtration.attach w) (R.filtration.inside w)

abbrev endpoints (w : R.New) (j : Fin 2) : (space (R.filtration.piece w) Y).obj 0 :=
  (select Y (R.filtration.inside w)).app (e j)

abbrev lowerEnds (w : R.New) (j : Fin 2) : (space (sections (R.before w).right) Y).obj 0 :=
  (select Y (R.inside w)).app (e j)

def Prior (w : R.New) := ∀ v, R.order.factor v w → R.Ready e v

theorem lower (w : R.New) (k : InjectiveFibrant Y) (h : R.Prior e w) :
    (R.before w).Relative (R.lowerEnds e w) :=
  (R.before w).induction _ k (fun v => h (R.earlier w v) (R.earlier_lt w v))

abbrev ground (w : R.New) :
    Below (sections (R.before w).left) (R.filtration.piece w) :=
  Below.trans (R.before w).initial (R.filtration.attach w)

def Seed (w : R.New) : Prop :=
  ∀ g : (space (sections (R.before w).left) Y).obj 1,
    (∀ j, (select Y (R.ground w)).app (R.endpoints e w j) = atEnd g j) →
    ∃ t, (∀ j, atEnd t j = R.endpoints e w j) ∧ (select Y (R.ground w)).app t = g

end Range


end Term

end
end WeakUnits.Theta.Positive.PureSite
