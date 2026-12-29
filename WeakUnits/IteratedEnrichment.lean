module
public import WeakUnits.ProductGraph

@[expose] public section

/-! # Iteration of small cartesian enrichment -/
namespace WeakUnits.StrictTower
open Ordinary (Category)
noncomputable section
variable {V : Cartesian} {A B C D : Enriched V} {T S : V.Obj}

open ProductGraph

def proj₁ (A B : Enriched V) : Functor (product A B) A where
  obj x := x.1
  hom _ _ := V.fst _ _
  unit T x := first_id T x
  comp f g := first_mul f g

def proj₂ (A B : Enriched V) : Functor (product A B) B where
  obj x := x.2
  hom _ _ := V.snd _ _
  unit T x := second_id T x
  comp f g := second_mul f g

def tuple (F : Functor C A) (G : Functor C B) : Functor C (product A B) where
  obj x := (F.obj x, G.obj x)
  hom x y := V.join (F.hom x y) (G.hom x y)
  unit T x := by
    refine ProductGraph.ext (A := A) (B := B) (x := (F.obj x, G.obj x))
      (y := (F.obj x, G.obj x)) ?_ ?_
    · rw [first_id]; unfold first; rw [V.assoc, V.first, F.unit]
    · rw [second_id]; unfold second; rw [V.assoc, V.second, G.unit]
  comp := by
    intro T x y z f g
    refine ProductGraph.ext (A := A) (B := B) (x := (F.obj x, G.obj x))
      (y := (F.obj z, G.obj z)) ?_ ?_
    · rw [first_mul]; unfold first; simp only [V.assoc, V.first, F.comp]
    · rw [second_mul]; unfold second; simp only [V.assoc, V.second, G.comp]

theorem tuple_first (F : Functor C A) (G : Functor C B) : (tuple F G).seq (proj₁ A B) = F :=
  Functor.ext (fun _ => rfl) fun _ _ => heq_of_eq (V.first _ _)

theorem tuple_second (F : Functor C A) (G : Functor C B) : (tuple F G).seq (proj₂ A B) = G :=
  Functor.ext (fun _ => rfl) fun _ _ => heq_of_eq (V.second _ _)

theorem tuple_eta (F : Functor C (product A B)) :
    tuple (F.seq (proj₁ A B)) (F.seq (proj₂ A B)) = F :=
  Functor.ext (fun _ => rfl) fun x y => heq_of_eq (V.components (F.hom x y))

def next (V : Cartesian) : Cartesian where
  toCategory := enrichments V
  pt := point V
  bang := toPoint
  unique := toPoint_unique
  pair := product
  fst := proj₁
  snd := proj₂
  join := tuple
  first := tuple_first
  second := tuple_second
  detect := by
    intro T A B F G h k
    exact (tuple_eta F).symm.trans ((congr (congrArg tuple h) k).trans (tuple_eta G))

/-- Strict unital n-categories and strict functors, built from sets. -/
def strict : Nat → Cartesian
  | 0 => sets
  | n+1 => next (strict n)

end
end WeakUnits.StrictTower
