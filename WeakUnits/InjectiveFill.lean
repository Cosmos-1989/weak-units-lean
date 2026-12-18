module
public import WeakUnits.ResolutionAdjunction
public import WeakUnits.EndpointTests
public import WeakUnits.CoreTests

@[expose] public section

/-! # Functorial injective replacement with prescribed extension properties -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Fill
variable {I : Type} (J : I → Test C)

def resolved (j : Test C) : Test C :=
  ⟨_,_,Resolution.lift j.inc,Resolution.monic j.mono⟩

abbrev Keys (I : Type) (C : Cat) := I ⊕ C.Obj × Fin 2 × Nat

def tests : Keys I C → Test C
  | .inl i => resolved (J i)
  | .inr (x,i,n) => Endpoints.test x i n

def raw (X : Pre C) := free (tests J) X

theorem objectwise (X : Pre C) (x : C.Obj) : KanObject ((raw J X).obj x) :=
  Endpoints.criterion x fun i n => closed (tests J) X (.inr (x,i,n))

def obj (X : Pre C) := Resolution.coherentDiagram (raw J X)

def map (f : Transform X Y) : Transform (obj J X) (obj J Y) :=
  transform (Ran.map (Ran.identical _) (asMor (SmallObject.map (tests J) f)))

def η (X : Pre C) : Transform X (obj J X) :=
  (SmallObject.unit (tests J) X).thenMap (transform (Ran.eta (whole (raw J X))))

theorem fibrant (X : Pre C) : InjectiveFibrant (obj J X) :=
  to_full (Ran.replaced (P := whole (raw J X)) (objectwise J X))

theorem extends_all (X : Pre C) (i : I) : Extends (J i).inc (obj J X) :=
  Resolution.extend_forward (closed (tests J) X (.inl i))

theorem mono (X : Pre C) : Mono (η J X) := fun x n =>
  (Ran.eta_mono (whole (raw J X)) x n).comp (unit_mono (tests J) X x n)

theorem map_id (X : Pre C) : map J (Transform.id X) = Transform.id (obj J X) := by
  unfold map
  rw [SmallObject.map_id]
  rfl

theorem map_seq (f : Transform X Y) (g : Transform Y Z) :
    map J (f.thenMap g) = (map J f).thenMap (map J g) := by
  unfold map
  rw [SmallObject.map_seq]
  rfl

theorem natural (f : Transform X Y) : (η J X).thenMap (map J f) = f.thenMap (η J Y) := by
  have e := congrArg transform
    (Ran.unit_natural (Ran.identical _) (asMor (SmallObject.map (tests J) f)))
  refine (congrArg (fun a => (SmallObject.unit (tests J) X).thenMap a) e).trans ?_
  exact congrArg (fun a => a.thenMap (transform (Ran.eta (whole (raw J Y)))))
    (SmallObject.natural (tests J) f)

theorem universal (X : Pre C) (k : InjectiveFibrant T)
    (h : ∀ i, TrivialFibration ((J i).inc.into T)) :
    TrivialFibration ((η J X).into T) := by
  have l (i : Keys I C) : TrivialFibration ((tests J i).inc.into T) := by
    rcases i with i|⟨x,i,n⟩
    · exact Resolution.valid (J i).inc (J i).mono k (h i)
    exact Endpoints.valid k x i n
  apply (KanFibration.trivial_iff (kan (mono J X) k)).mpr
  exact (into_equiv (f := transform (Ran.eta (whole (raw J X))))
    (Ran.unit_id (whole (raw J X))) k).comp (HEquiv.of_trivial (free_trivial (tests J) X T l))

end Fill

end
end Entire
end Positive
end WeakUnits.Theta
