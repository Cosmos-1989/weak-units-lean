module
public import WeakUnits.FoldedRetracts

@[expose] public section

/-! # Passing completeness and top truncation to possibly empty summands -/

namespace WeakUnits.Theta
open Site
open Pasting (Arrow Simp Map simplex KanObject HEquiv SimpIso)
variable {C : Cat} {X Y Z : Pre C} {n m k : Nat}
namespace Positive
open Strings Collapse.Wreath

namespace Rect
noncomputable section
namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
open Outer (CompleteSegal)
variable {U V W : Pre (product n)} {R S T : Pre (product (n+1))}

open Pasting (Truncated TrivialFibration PartialMap val_eq)
open Assembly (fullSum fullProd)
open Assembly.Sums (disc putAll factor select select_put put put_same casesMap)

theorem truncated_retract {A B : Simp} (i : Map A B) (r : Map B A)
    (s : i.thenMap r = Pasting.identity A) (h : Truncated B) : Truncated A := by
  have ret (c) : r.components (i.components c) = c :=
    Quotient.inductionOn c fun x => congrArg A.cls (congrArg (fun u => Map.app u x) s)
  apply TrivialFibration.by_constant A.quotient
  intro Z U V j a c e
  obtain ⟨b,l,w⟩ := h j (a.post i) (PartialMap.constant (i.components c) V)
    (PartialMap.ext fun t k => (i.quotient_natural _).trans (congrArg i.components (e t k)))
  refine ⟨b.post r,PartialMap.ext fun t k => ?_,fun t k => ?_⟩
  · exact (congrArg r.app (val_eq l t k)).trans (congrArg (fun u => Map.app u (a.val t k)) s)
  · exact (r.quotient_natural (b.val t k)).trans
      ((congrArg r.components (val_eq w t k)).trans (ret c))

theorem tuple_retract (i : Transform R S) (r : Transform S R)
    (s : i.thenMap r = Transform.id R) (z : Tuple.Points R m) :
    ∃ g : Transform (Tuple.fibre S (Tuple.send i z)) (Tuple.fibre R z),
      (Tuple.induced i z).thenMap g = Transform.id _ := by
  have d : Tuple.send r (Tuple.send i z) = z := congrArg (fun f => Tuple.send f z) s
  have aux (y : Tuple.Points R m) (e : Tuple.send r (Tuple.send i z) = y) :
      ∃ g : Transform (Tuple.fibre S (Tuple.send i z)) (Tuple.fibre R y),
        ∀ t k (a : ((Tuple.fibre S (Tuple.send i z)).obj t).obj k),
          ((g.val t).app a).val = (r.val (m,t)).app a.val := by
    subst y
    exact ⟨Tuple.induced r _,fun _ _ _ => rfl⟩
  obtain ⟨g,e⟩ := aux z d
  exact ⟨g,Transform.ext fun t _ x => Subtype.ext
    ((e t _ _).trans (SmallObject.apply_eq s x.val))⟩

theorem TopHoms.retract (i : Transform U V) (r : Transform V U)
    (s : i.thenMap r = Transform.id U) (h : TopHoms V) : TopHoms U := by
  induction n with
  | zero => exact truncated_retract (i.val ()) (r.val ()) (congrArg (fun f => f.val ()) s) h
  | succ n ih =>
    intro z
    obtain ⟨g,e⟩ := tuple_retract i r s z
    exact ih (Tuple.induced i z) g e (h _)

def firstGrid : ∀ (n : Nat) (t : (product n).Obj), (product n).hom (product n).pt t
  | 0, _ => ()
  | n+1, t => (Arrow.pick 0,firstGrid n t.2)

variable {I : Type} {E : I → Pre (product n)}

theorem sum_injective (k : ∀ i, InjectiveFibrant (E i)) : InjectiveFibrant (fullSum E) :=
  injective_retract (putAll E (firstGrid n)) (select E) (Transform.ext (select_put E (firstGrid n)))
    (Assembly.injective (Y := factor E) (fun
      | none => DiscreteTarget.fibrant _
      | some j => k j.val))

theorem summand (k : ∀ i, InjectiveFibrant (E i)) (h : Fold n (fullSum E))
    (t : TopHoms (fullSum E)) (j : I) : Fold n (E j) ∧ TopHoms (E j) := by
  by_cases d : Nonempty (((E j).obj (product n).pt).obj 0)
  · let i : Transform (E j) (fullSum E) :=
      ⟨fun _ => ⟨fun x => ⟨j,x⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    let r := casesMap (put E ⟨j,d⟩)
    have s : i.thenMap r = Transform.id _ := Transform.ext fun _ _ z => put_same E ⟨j,d⟩ z
    exact ⟨Fold.retract i r s h,TopHoms.retract i r s t⟩
  have none {x m} (z : ((E j).obj x).obj m) : False :=
    d ⟨((E j).obj _).act (Arrow.pick 0) (((E j).act (firstGrid n x)).app z)⟩
  let f : Transform (E j) (disc (product n) Empty) :=
    ⟨fun _ => ⟨fun z => (none z).elim,fun _ z => (none z).elim⟩,fun _ z => (none z).elim⟩
  have w (x) : HEquiv (f.val x) := .of_trivial (TrivialFibration.of_bijective
    (fun _ x _ _ => (none x).elim) (fun _ z => Empty.elim z))
  have a : Fold n (disc (product n) Empty) :=
    forward (Assembly.Sums.discrete_complete n Empty)
      (DiscreteTarget.fibrant _) (Transform.id _)
      (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩)
  have b : TopHoms (disc (product n) Empty) := by
    cases n with
    | zero => exact Pasting.discrete_truncated _
    | succ n => exact fun z => Empty.elim (z 0)
  exact ⟨a.pull (k j) f w,TopHoms.pull (k j) a.injective f w b⟩

end Multi
end
end Rect
end Positive
end WeakUnits.Theta
