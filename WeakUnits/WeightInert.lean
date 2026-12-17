module
public import WeakUnits.EdgeAssessment

@[expose] public section

/-! # The three coordinates of the weight on a computad -/
namespace WeakUnits.Interval
open Theta Pasting Theta.Site Stack
variable {C : Type} {A B : Category C} {T : Stack A B}

def Length.top (L : Length A) : Valuation A where
  score a := ⟨L.rank a,0,0⟩
  zero a := by simp only [Weight.nil,Weight.mk.injEq,and_true,L.zero]
  plus h := by simp only [Weight.plus,L.add h]

def Length.middle (L : Length A) : Valuation A where
  score a := ⟨0,L.rank a,0⟩
  zero a := by simp only [Weight.nil,Weight.mk.injEq,true_and,and_true,L.zero]
  plus h := by simp only [Weight.plus,L.add h,Nat.add_zero]

namespace Stack.Label
variable {X Y : Board} {q : Label T Y} {f : Hom X Y}

theorem base_inert (u : (Support.thetaSystem 2).inert f) {i j} (a : Cross f.outer i j) :
    (q.pull f).base.edge i = ((q.string j).res (Hom.outer (f.inner i j a))).total := by
  rw [base_edge]
  exact congrArg (Chain.total (A := A) (n := Shape.len (X.slot i))) (q.inert_col u.1 a)

theorem score (top : Valuation A) (low : Valuation B)
    (strong : ∀ x y, (top.score x).lt (top.score y) → (low.score x).lt (low.score y))
    (h : q.base.Positive) (k : ∀ i, (q.string i).Positive)
    (u : (Support.thetaSystem 2).inert f) :
    (low.score (q.pull f).base.total).Test (low.score q.base.total)
      ((Support.thetaSystem 2).active f) := by
  refine low.inert (p := (q.pull f).base) (f := f.outer)
    (P := fun i j a => (Support.thetaSystem 1).active (f.inner i j a)) h u.1 ?_
  intro i j a
  rw [base_inert u a,base_edge]
  rcases top.subinterval (k j) (Hom.outer (f.inner i j a)) with t|⟨_,g⟩
  · exact .inl (strong _ _ t)
  exact .inr ⟨congrArg low.score (Chain.res_active _ g),(OrdinalShape.active_iff _).mpr g⟩

end Stack.Label
end WeakUnits.Interval

namespace WeakUnits.Rewriting
open Interval Theta Theta.Site Stack Strict3
variable {P : Rules} {Z : Three P}

def planeWeight (a : Cell P) : Weight := ⟨0,a.count,a.src.length⟩
def spaceWeight (a : Cell3 Z) : Weight := ⟨a.count,a.src.count,a.src.src.length⟩
def insideWeight (a : Cell3 Z) : Weight := ⟨a.count,a.src.count,0⟩

noncomputable def outerPlane (P : Rules) : Valuation (free P).row where
  score := planeWeight
  zero a := by
    rw [← (planeWidth P).zero]
    change planeWeight a = Weight.nil ↔ (Cell.src a).length = 0
    simp only [planeWeight,Weight.nil,Weight.mk.injEq,true_and]
    exact ⟨And.right,fun e => ⟨(Cell.zero_iff _).mpr (by
      have t := Cell.blank (List.length_eq_zero_iff.mp e)
      rw [t]; rfl),e⟩⟩
  plus := by
    rintro a b _ ⟨_,rfl⟩
    change Cell P at a b
    change planeWeight (Cell.tensor a b) = _
    simp only [planeWeight,Cell.count_tensor,Cell.src_tensor,List.length_append,Weight.plus,Nat.add_zero]

noncomputable def outerSpace (Z : Three P) : Valuation (strict Z).high.row where
  score := spaceWeight
  zero a := by
    rw [← (spaceWidth Z).zero]
    change spaceWeight a = Weight.nil ↔ (Cell3.src a).src.length = 0
    constructor
    · intro e; exact congrArg Weight.bottom e
    intro e
    have t := Cell3.blank (List.length_eq_zero_iff.mp e)
    rw [t]; rfl
  plus := by
    rintro a b _ ⟨_,rfl⟩
    change spaceWeight (Axis.horizontal.lower a b) = _
    have g : Axis.horizontal.Fits (Cell3.src a) (Cell3.src b) := trivial
    simp only [spaceWeight,Axis.count_lower g,Axis.src_lower g,Axis.prod,
      Cell.count_tensor,Cell.src_tensor,List.length_append,Weight.plus]

noncomputable def middleSpace (Z : Three P) : Valuation (strict Z).high.vertical where
  score := insideWeight
  zero a := by
    rw [← (spaceLength Z).zero]
    change insideWeight a = Weight.nil ↔ (Cell3.src a).count = 0
    constructor
    · intro e; exact congrArg Weight.middle e
    intro e
    exact (show insideWeight a = Weight.nil from by
      simp only [insideWeight,Weight.nil,Weight.mk.injEq,e,and_true]
      exact (Cell3.zero_iff _).mpr (Cell3.stationary e))
  plus := by
    rintro a b _ ⟨h,rfl⟩
    change insideWeight (Axis.vertical.lower a b) = _
    have g : Axis.vertical.Fits (Cell3.src a) (Cell3.src b) := h
    have t : (Cell3.src a).dst = (Cell3.src b).src := g
    simp only [insideWeight,Axis.count_lower g,Axis.src_lower g,Axis.prod,
      Cell.count_seq t,Weight.plus,Nat.add_zero]

end WeakUnits.Rewriting
