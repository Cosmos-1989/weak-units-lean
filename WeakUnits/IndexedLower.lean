module
public import WeakUnits.IndexedGenerators

@[expose] public section

/-! # Truncating an entire diagram and its splitting on the pure site -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
variable {R₀ : Target J (siteCat (n+1))}

namespace Target

abbrev lowArrow {P Q : Pre (siteCat (n+1))} (f : Transform P Q) :
    Transform (Lower.restrict P) (Lower.restrict Q) :=
  Augmented.map ((Augmented.forgetMap f).pull (Lower.included n))

def lower (R : Target J (siteCat (n+1))) : Target J (siteCat n) where
  obj a := Lower.restrict (R.obj a)
  res f := lowArrow (R.res f)
  one := by
    rintro a (_|x) k t
    · cases t
    exact R.one t
  mul := by
    rintro a b c (_|x) k f g t
    · cases t
    exact R.mul f g t

def Splitting.lower (u : R₀.Splitting) : R₀.lower.Splitting where
  map :=
    { val := fun a =>
        { val := fun
            | some x => (u.map.val a).val (some ((Lower.included n).obj x))
            | none => Incoming.project (R₀.lower.row none) a
          natural := by
            intro x y k f s
            cases y with
            | none => exact Empty.elim ((Incoming.project (R₀.lower.row none) a).app s)
            | some y =>
              cases x with
              | none => cases f
              | some x =>
                exact (u.map.val a).natural
                  (Augmented.arr ((Lower.included n).map f.val) ((Lower.included n).keep f.property)) s }
      natural := by
        rintro a b (_|x) k i s
        · exact Empty.elim ((Incoming.project (R₀.lower.row none) b).app s)
        exact u.map.natural i s }
  retract := by
    rintro a (_|x) k s
    · cases s
    exact u.retract s

abbrev at₃ (R : Target J (siteCat 4)) := R.lower
abbrev at₂ (R : Target J (siteCat 4)) := R.lower.lower
abbrev at₁ (R : Target J (siteCat 4)) := R.lower.lower.lower

end Target

end
end WeakUnits.Theta.Indexed
