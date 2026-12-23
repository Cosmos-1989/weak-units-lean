module
public import WeakUnits.SelectorTest
public import WeakUnits.BinaryPresentation

@[expose] public section

/-! # Strict products with a marked resolution of a point -/
namespace WeakUnits.Theta.Positive
open Site
open Disks (globes)
open Realization (realize insert send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (IsPoint)
open Pasting.Coordinates (joint)
noncomputable section
namespace Selector
open Assembly (pairMarks Realized)
variable {n : Nat} {P Q R S : Space (site n)}
  {A : Marking (globes n) P} {B : Marking (globes n) Q}
  {D : Marking (globes n) R} {E : Marking (globes n) S}

def first (A : Marking (globes n) P) (B : Marking (globes n) Q) :
    Marking.Hom (pairMarks A B) A := ⟨P.fst Q,fun _ _ h => h.1⟩

def second (A : Marking (globes n) P) (B : Marking (globes n) Q) :
    Marking.Hom (pairMarks A B) B := ⟨P.snd Q,fun _ _ h => h.2⟩

def over (f : Marking.Hom A D) (g : Marking.Hom B E) :
    Marking.Hom (pairMarks A B) (pairMarks D E) :=
  ⟨f.map.prod g.map,fun i t h => ⟨f.keep i t.1 h.1,g.keep i t.2 h.2⟩⟩

def Compatible (A : Marking (globes n) P) (B : Marking (globes n) Q) : Prop :=
  Realized (pairMarks A B) ((insert A).prod (insert B)) (X := (realize A).prod (realize B))

theorem compatible_iff : Compatible A B ↔ ∀ t,
    HEquiv (joint ((send (first A B)).val t) ((send (second A B)).val t)) := by
  let d := (send (first A B)).pair (send (second A B))
  have sq : (insert (pairMarks A B)).seq (arrow (site n) d) = (insert A).prod (insert B) := by
    apply Mor.ext
    intro r m v
    exact Prod.ext (congrArg (fun f => (Mor.val f r).app (m := m) v)
        (Realization.natural (first A B)))
      (congrArg (fun f => (Mor.val f r).app (m := m) v)
        (Realization.natural (second A B)))
  have k := Assembly.binary_complete (Realization.complete A) (Realization.complete B)
  have v := (Realization.adjoints _ k _).mp ⟨d,sq⟩
  refine (Assembly.realized_iff _ _ k).trans ?_
  exact ⟨fun ⟨_,p⟩ => (Realization.pointwise_iff _ k v sq).mpr p,fun h =>
    ⟨v,(Realization.pointwise_iff _ k v sq).mp h⟩⟩

theorem Compatible.pair (h : Compatible A B) (t : (theta n).Obj) :
    HEquiv (joint ((send (first A B)).val t) ((send (second A B)).val t)) :=
  compatible_iff.mp h t

theorem compatible_family {I : Type} {F : I → Space (site n)}
    (M : ∀ i, Marking (globes n) (F i)) (s : Assembly.stable M (fun i => insert (M i)))
    (i j : I) : Compatible (M i) (M j) :=
  Assembly.binary M _ (Assembly.realizes M _ s (fun i => Realization.complete (M i))) i j

def Point (A : Marking (globes n) P) : Prop :=
  ∀ t, IsPoint ((realize A).obj t)

def extend (A : Marking (globes n) P) (z : ((realize A).obj (theta n).pt).obj 0)
    (t : (theta n).Obj) := ((realize A).act ((theta n).last t)).app z

theorem Point.drop_left (h : Point A) (z : ((realize A).obj (theta n).pt).obj 0)
    (e : Compatible A B) : Pointwise (send (second A B)) :=
  fun t => (h t).forget (extend A z t) (e.pair t)

theorem Point.drop_right (h : Point B) (z : ((realize B).obj (theta n).pt).obj 0)
    (e : Compatible A B) : Pointwise (send (first A B)) :=
  fun t => (h t).forget (extend B z t) (Pasting.Translation.flip (e.pair t))

end Selector
end
end WeakUnits.Theta.Positive
