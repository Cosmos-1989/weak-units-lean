module
public import WeakUnits.DiscardAugmentation
public import WeakUnits.PointLabels

@[expose] public section

/-! # Vertices of the actual transformation complex at an arbitrary target -/

namespace WeakUnits.Theta.Positive.Concrete
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
variable {C : Cat} {W : Wide C} {X : SetPre (Augmented.cat W)} {A B : Part X}
    {R S : Pre (Augmented.cat W)} {K L : Simp}

def fromVertex (e : (Site.space A R).obj 0) : Mor (actual A) (Augmented.forget R) :=
  Augmented.forgetMap (NatMap.fromVertices (X := R) (K := A.asPre) e.map)

def asVertex (h : NoExtra A) (q : Mor (actual A) (Augmented.forget R)) :
    (Site.space A R).obj 0 where
  val := fun {x} => match x with
    | none => fun t k => (h t k).elim
    | some x => fun t k => (q.val x).app (m := 0) ⟨t,k⟩
  natural := by
    rintro (_|x) (_|y) f t k
    · exact (h t k).elim
    · cases f
    · exact (h t k).elim
    exact q.natural (n := 0) f.val f.property ⟨t,k⟩

theorem from_as (h : NoExtra A) (q : Mor (actual A) (Augmented.forget R)) :
    fromVertex (asVertex h q) = q := by
  apply Mor.ext
  intro x m s
  exact ((q.val x).natural (Arrow.drop m) s).symm

theorem as_from (h : NoExtra A) (e : (Site.space A R).obj 0) :
    asVertex h (fromVertex e) = e := by
  apply Site.Label.ext
  rintro (_|x) t k
  · exact (h t k).elim
  exact (R.obj (some x)).constant_zero _

theorem endpoints (i : Below A B) (e : (Site.space B R).obj 0) :
    fromVertex ((select R i).app e) =
      (Augmented.forgetMap (Entire.Core.partMap i)).seq (fromVertex e) := rfl

end
end WeakUnits.Theta.Positive.Concrete
