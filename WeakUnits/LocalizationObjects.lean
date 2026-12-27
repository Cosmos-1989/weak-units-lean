module
public import WeakUnits.RezkLocalization

@[expose] public section

/-! # Marking-sensitive localization in the complete Segal model -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B} {F : RelFun C D}

def InvertsMarks (i : Hom (ordinary C) A) := ∀ x, marks C x → Weak A (i.app x)

def testMap (h : InvertsMarks i) (Z : Space.{1} 1) : Hom (MapSpace A Z) (inverting C Z) :=
  markedPre (into i (marks C) Z h)

/-- A presentation by a complete Segal space, with mapping tests on all
    complete targets. No specific construction of the presentation is required. -/
structure Presents (i : Hom (ordinary C) A) : Prop where
  complete : CSS.Complete A
  arrows : InvertsMarks i
  universal : ∀ {Z : Space.{1} 1}, CSS.Complete Z → Invertible (testMap arrows Z)

theorem presents (k : Ids C) : Presents (localize k) :=
  ⟨CSS.isComplete C,localizes_arrows k,fun d => (localization k d).invertible⟩

theorem carries (F : RelFun C D) (x : (ordinary C).pt edge 0) (h : marks C x) :
    marks D ((onOrdinary F).app x) := F.weak _ h

def pull (F : RelFun C D) (Z : Space.{1} 1) :
    Hom (inverting D Z) (inverting C Z) :=
  land ((incl _).comp (restrict (onOrdinary F) Z)) (fun t x h => t.property _ (carries F x h))

def Equivalence (F : RelFun C D) :=
  ∀ {Z : Space.{1} 1}, CSS.Complete Z → Invertible (pull F Z)

theorem pull_id (C : Relative.{1,0}) (Z : Space.{1} 1) : pull (.identity C) Z = Hom.id _ := rfl

theorem pull_comp (F : RelFun C D) (G : RelFun D E) (Z : Space.{1} 1) :
    pull (F.follow G) Z = (pull G Z).comp (pull F Z) := rfl

theorem Equivalence.comp {G : RelFun D E} (h : Equivalence F) (k : Equivalence G) :
    Equivalence (F.follow G) := fun d => (k d).comp (h d)

theorem local_square {g : Hom A B} (u : InvertsMarks i) (v : InvertsMarks j)
    (e : Homotopic (i.comp g) ((onOrdinary F).comp j)) (Z : Space.{1} 1) :
    Homotopic ((restrict g Z).comp (testMap u Z)) ((testMap v Z).comp (pull F Z)) :=
  Closed.reflect (selected_closed _ _) (e.before Z).zero

end MG

end
end WeakUnits.Rezk.Kan
