module
public import WeakUnits.UnitEndpoints

@[expose] public section

/-! # Paths of objects and the equivalence components in the hom space -/
namespace WeakUnits.Theta.Positive.Outer
open Site Strings Collapse.Wreath Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Pasting.Arc (fibre atEnd)
open Pasting.Fillers (Acyclic Level between)
open Action (atPair hom)
noncomputable section
variable {C : Cat} {n m d : Nat} {X : Pre (wreath C)}

namespace UnitPaths

variable {S : Support C} {W : Wide C} {Z : Simp} {A : Boundary (restrict W.step X) Z}
variable (X) (a b : (ob X).obj 0)

def equivalences : Pasting.Sub (Action.space X a b) where
  has t := (one X).saturation.has t.val
  stable f _ h := (one X).saturation.stable f h

theorem closed_equivalences : Pasting.ComponentsOf.Closed (equivalences X a b) := by
  intro m l v w e h
  let i := (atPair X a b C.pt).incl
  exact Pasting.ComponentsOf.saturated (one X) ((i.quotient_natural v).trans
    ((congrArg i.components e).trans (i.quotient_natural w).symm)) h

def pairIso :
    SimpIso (equivalences X a b).toSimp (fibre (target X a) b).toSimp where
  to :=
    { app := fun u => ⟨⟨⟨u.val.val,u.property⟩,u.val.property.1⟩,u.val.property.2⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun u => ⟨⟨u.val.val.val,u.val.property,u.property⟩,u.val.val.property⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

def unitAt : (atSource X a).obj 0 :=
  ⟨(Pasting.Degeneracy.inject (one X)).app a,(dom_one a).trans ((ob X).constant_zero _).symm⟩

theorem unit_value : (target X a).app (unitAt X a) = a := cod_one a

variable {X}
theorem compare (k : SegalFibrant S.wreathSystem X) (u : Complete A) (a b : (ob X).obj 0) :
    ∃ f : Map (equivalences X a b).toSimp (between a b), HEquiv f := by
  have r := Pasting.Fillers.path_model (atSource_acyclic k u a) (target_kan k a)
    (object_kan k.injective _) (unitAt X a) b
  rw [unit_value] at r
  obtain ⟨_,v⟩ := r
  exact ⟨_,(HEquiv.of_trivial (pairIso X a b).trivial).comp v⟩

theorem raise (k : SegalFibrant S.wreathSystem X) (u : Complete A)
    (t : ∀ a b, KanObject (Action.space X a b)) (l : ∀ a b, Level n (Action.space X a b)) :
    Level (n+1) (ob X) := by
  intro a b
  obtain ⟨_,e⟩ := compare k u a b
  have c : Pasting.ComponentsOf.Closed (equivalences X a b) := closed_equivalences X a b
  exact (Level.iff (Pasting.ComponentsOf.kan c (t a b))
    (Pasting.Fillers.between_kan (object_kan k.injective _) a b) e).mp (Level.union c (t a b) (l a b))

open Rect.Multi (Top)

theorem object_level {X : Pre (theta n)} (k : CompleteSegal X) (t : Top X) :
    Level n (X.obj (theta n).pt) := by
  induction n with
  | zero => exact t
  | succ n ih =>
    apply raise (S := Support.thetaSystem n) k.fibrant (Total.first k.complete)
    · exact fun a b => object_kan (k.hom a b).fibrant.injective _
    exact fun a b => ih (k.hom a b) (Top.homs k t a b)

theorem hom_level {X : Pre (theta (n+1))} (k : CompleteSegal X) (t : Top X)
    (a b : (ob (C := theta n) X).obj 0) : Level n (Action.space X a b) :=
  object_level (k.hom a b) (Top.homs k t a b)

end UnitPaths
end
end WeakUnits.Theta.Positive.Outer
