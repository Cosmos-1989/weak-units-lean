module
public import WeakUnits.TamRecLocalization

@[expose] public section

/-!
# Products, disjoint unions and hom fibres of the recursive objects

The recursive Segal condition is imposed on all outer levels. A product
of strings and a string of products have canonically isomorphic tuple
fibres, including the empty tuple of edges. The corresponding isomorphisms
transport coverage in all dimensions.
-/
namespace WeakUnits.Tamsamani.Recursive
open Transfer
universe u v
variable {n m k : Nat} {p : Shape n} {I : Type v}
  {X Y : I → Space.{u} n} {A : I → Space.{u} (n+1)}

def productMap (f : ∀ i, Hom (X i) (Y i)) : Hom (product X) (product Y) where
  app x i := (f i).app (x i)
  nat a s x := funext fun i => (f i).nat a s (x i)

def tupleAt (a : Tuple (product A) m) (i : I) : Tuple (A i) m :=
  fun j => a j i

/-- Tuple fibres commute with products. -/
def separate (a : Tuple (product A) m) :
    Hom (fibre (product A) a) (product (fun i => fibre (A i) (tupleAt a i))) where
  app x i := (fibreNat (proj A i) a).app x
  nat _ _ _ := rfl

theorem separate_iso (a : Tuple (product A) m) : Iso (separate a) := by
  intro p k
  constructor
  · intro x y e
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  · intro y
    exact ⟨⟨fun i => (y i).val,fun j => funext fun i => (y i).property j⟩,rfl⟩

theorem product_coverage (f : ∀ i, Hom (X i) (Y i)) (h : ∀ i, DiscreteCoverage (f i)) :
    DiscreteCoverage (productMap f) := by
  induction n with
  | zero => exact product_iso f h
  | succ n ih =>
    constructor
    · intro y
      obtain ⟨x,hx⟩ := Classical.skolem.mp (fun i => (h i).1 (y i))
      exact ⟨x,funext hx⟩
    · intro m a
      let b : Tuple (product Y) m := fun j => (productMap f).app (a j)
      refine (across_iff _ _ _ (separate_iso a) (separate_iso b) ?_).mpr
        (ih (fun i => fibreNat (f i) (tupleAt a i)) (fun i => (h i).2 m (tupleAt a i)))
      exact fun _ => rfl

/-- Swap the edge and diagram coordinates. -/
def separateEdges (a : Tuple (product A) m) :
    Hom (product (edgeFibre a)) (product (fun i => product (edgeFibre (tupleAt a i)))) where
  app x i j := (separate (A := A) (a ∘ (spineEdge j).app)).app (x j) i
  nat _ _ _ := rfl

theorem separateEdges_iso (a : Tuple (product A) m) : Iso (separateEdges a) := by
  intro p k
  constructor
  · intro x y e
    funext j
    apply (separate_iso (A := A) (a ∘ (spineEdge j).app) p k).1
    exact funext fun i => congrFun (congrFun e i) j
  · intro y
    obtain ⟨x,hx⟩ := Classical.skolem.mp (fun j =>
      (separate_iso (A := A) (m := 1) (a ∘ (spineEdge (m := m) j).app) p k).2
        (fun i => y i j))
    exact ⟨x,funext fun i => funext fun j => congrFun (hx j) i⟩

/-- The product is again strong. Arbitrary products at this stage are
products of sets, so no infinite product property of π₀ is used. -/
theorem strong_product (h : ∀ i, Strong (X i)) : Strong (product X) := by
  induction n with
  | zero => exact fun x s t => funext fun i => h i (x i) s t
  | succ n ih =>
    refine ⟨?_,?_,?_⟩
    · intro p k x q l b c e s t
      exact funext fun i => (h i).1 (x i) _ _ e s t
    · intro m
      exact ih (X := fun i => layer (X i) m) (fun i => (h i).2.1 m)
    · intro m a
      refine (across_iff _ _ _ (separate_iso a) (separateEdges_iso a) ?_).mpr
        (product_coverage (fun i => segalMap (tupleAt a i))
          (fun i => (h i).2.2 m (tupleAt a i)))
      exact fun _ => rfl

/-- Every strict tuple fibre of a strong object is itself strong. -/
theorem strong_fibre {U : Space (n+1)} (h : Strong U) (a : Tuple U m) :
    Strong (fibre U a) :=
  strong_summand (splitLayer h.1 m) (h.2.1 m) a

theorem strong_strings {U : Space (n+1)} (h : Strong U) (m : Nat) :
    Strong (strings U m) :=
  strong_sum (sumSplit _) (fun a => strong_product
    (X := edgeFibre a) (fun i => strong_fibre h (a ∘ (spineEdge i).app)))

/-- The full Segal map has recursive objects on both sides and passes
the stronger coverage test. -/
theorem segal_comparison {U : Space (n+1)} (h : Strong U) (m : Nat) :
    RecursiveObject (layer U m) ∧ RecursiveObject (strings U m) ∧
      DiscreteCoverage (segal h.1 m) :=
  ⟨recursive_of_strong (h.2.1 m),recursive_of_strong (strong_strings h m),
    segal_sum h.1 m (h.2.2 m)⟩

end WeakUnits.Tamsamani.Recursive
