module
public import WeakUnits.MatchingSegal

@[expose] public section

/-! # Projections of the actual middle object on each prescribed boundary -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Matching
open Pasting.Arc (atEnd Joins Covers Separates)
variable {a b c : (siteCat n).Obj}

variable {D E F : Data n}

def Side (r : Rim D c) (j : Fin 2) :=
  {x : (D.A j).obj c // ((bound n).unitAt (D.A j)).app x = r.post (D.leg j)}

def Joint (r : Rim D c) := {t : Pair D c // t.rim = r}

def read (r : Rim D c) (j : Fin 2) (x : Side r j) : (D.Y.obj c).obj 0 :=
  (D.mark j).app x.val

def project (r : Rim D c) (j : Fin 2) (x : Joint r) : Side r j :=
  ⟨x.val.cells j,(x.val.faces j).trans (congrArg (fun v => v.post (D.leg j)) x.property)⟩

abbrev motion (r : Rim D c) : (((bound n).right D.Y).obj c).obj 1 := r.post D.path

theorem over (r : Rim D c) (j) (x : Side r j) :
    (boundary D c).app (read r j x) = atEnd (motion r) j := by
  apply Label.ext
  intro a f h
  exact ((D.mark j).natural f x.val).symm.trans
    ((congrArg (D.mark j).app (Label.at_eq x.property f h)).trans (D.ends _ j).symm)

abbrev Graph (r : Rim D c) :=
  Pasting.Arc.Pairs (boundary D c) (motion r) (read r 0) (read r 1)

def graph (r : Rim D c) (t : Joint r) : Graph r := by
  refine ⟨(project r 0 t,project r 1 t),?_⟩
  change Joins (boundary D c) (motion r) (marked D t.val.cells 0) (marked D t.val.cells 1)
  exact (congrArg (fun z => Joins (boundary D c) (motion z)
    (marked D t.val.cells 0) (marked D t.val.cells 1)) t.property).mp t.val.link

theorem graph_inj (r : Rim D c) : Function.Injective (graph r) := by
  intro t u h
  apply Subtype.ext
  refine Pair.ext (t.property.trans u.property.symm) ?_
  intro j
  rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
  · exact congrArg (fun p : Graph r => p.val.1.val) h
  exact congrArg (fun p : Graph r => p.val.2.val) h

def pairOf (r : Rim D c) (p : Graph r) : Joint r :=
  let s : ∀ j, Side r j := Fin.cases p.val.1 (Fin.cases p.val.2 (fun v => Fin.elim0 v))
  ⟨⟨r,fun j => (s j).val,fun j => (s j).property,by exact p.property⟩,rfl⟩

theorem graph_onto (r : Rim D c) : Function.Surjective (graph r) :=
  fun p => ⟨pairOf r p,rfl⟩

/-- The two labels identify their respective cell sets with the components
in the strict fibres of the boundary map. -/
structure Classifies (r : Rim D c) : Prop where
  onto : ∀ j t, (boundary D c).app t = atEnd (motion r) j →
    ∃ x, Pasting.Arc.Rel (boundary D c) t (read r j x)
  one : ∀ j, Separates (boundary D c) (read r j)

theorem fibres (h : InjectiveFibrant D.Y) (r : Rim D c) (k : Classifies r) (j : Fin 2) :
    Function.Injective (project r j) ∧ Function.Surjective (project r j) := by
  have l : Pasting.KanFibration (boundary D c) := evaluate_fib h _
  have t (j) : Covers (boundary D c) (atEnd (motion r) j) (read r j) := ⟨over r j,k.onto j⟩
  obtain ⟨p,q⟩ := Pasting.Arc.Pairs.onto l (t 0) (t 1)
  rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
  · refine ⟨fun u v e => graph_inj r (Pasting.Arc.Pairs.left_injective l (k.one 1)
      (a₁ := graph r u) (a₂ := graph r v) e),?_⟩
    intro z
    obtain ⟨w,e⟩ := p z
    exact ⟨pairOf r w,e⟩
  refine ⟨fun u v e => graph_inj r (Pasting.Arc.Pairs.right_injective l (k.one 0)
    (a₁ := graph r u) (a₂ := graph r v) e),?_⟩
  intro z
  obtain ⟨w,e⟩ := q z
  exact ⟨pairOf r w,e⟩

end Matching

end
end WeakUnits.Theta.Positive.PureSite
