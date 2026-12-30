module
public import WeakUnits.TamProductClasses

@[expose] public section

/-! # Closure of recursive models and their equivalences under small products -/
namespace WeakUnits.Tamsamani.Recursive.Essential.SmallProducts
open Transfer
universe u
variable {n m : Nat} {I : Type u} {A B : I → Space.{u} n}
    {U : I → Space.{u} (n+1)}

theorem preserve (b : ∀ i, T (B i)) (f : ∀ i, Hom (A i) (B i))
    (h : ∀ i, DK (f i)) : DK (productMap f) := by
  induction n with
  | zero => exact product_iso f h
  | succ n ih =>
    constructor
    · intro y
      obtain ⟨x,hx⟩ := Classical.skolem.mp (fun i => (h i).1 (y i))
      exact ⟨x,joint n.succ b _ _ hx⟩
    · intro a
      let t : Tuple (product B) 1 := fun j => (productMap f).app (a j)
      refine (transport _ _ _ (separate_iso a) (separate_iso t) ?_).mpr
        (ih (fun i => fibre_T (b i) (tupleAt t i))
          (fun i => fibreNat (f i) (tupleAt a i))
          (fun i => (h i).2 (tupleAt a i)))
      exact fun _ => rfl

theorem closed (h : ∀ i, T (A i)) : T (product A) := by
  induction n with
  | zero => exact fun x s t => funext fun i => h i (x i) s t
  | succ n ih =>
    have w i := (criterion _).mp (h i)
    refine (criterion _).mpr ⟨?_,?_,?_⟩
    · intro p k x q l b c e s t
      exact funext fun i => (w i).1 (x i) _ _ e s t
    · intro m
      exact ih (A := fun i => layer (A i) m) (fun i => (w i).2.1 m)
    · intro m a
      have v (i : I) : T (product (edgeFibre (tupleAt a i))) :=
        product_T (List.finRange m) (fun j => List.mem_finRange j)
          (fun _ => fibre_T (h i) _)
      refine (transport _ _ _ (separate_iso a) (separateEdges_iso a) ?_).mpr
        (preserve v (fun i => segalMap (tupleAt a i))
          (fun i => (w i).2.2 m (tupleAt a i)))
      exact fun _ => rfl

end WeakUnits.Tamsamani.Recursive.Essential.SmallProducts
