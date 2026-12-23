module
public import WeakUnits.ColumnComparison
public import WeakUnits.TranslationsOnClasses

@[expose] public section

/-! # A Dwyer–Kan criterion indexed by named columns -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Disks (globes)
open Realization (realize insert send Pointwise)
open Outer (CompleteSegal ob)
open Outer.Action (atPair hom)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)
open Assembly (pairMarks)
noncomputable section
namespace NamedColumn
variable {n : Nat} {P Q R : Space (site (n+1))} {X Y Z : Space (site n)}
  {M : Marking (globes (n+1)) P} {N : Marking (globes (n+1)) Q} {H : Marking (globes (n+1)) R}
  {A : Marking (globes n) X} {B : Marking (globes n) Y} {D : Marking (globes n) Z}
  {a b : (P.obj (theta (n+1)).pt).obj 0} {c d : (Q.obj (theta (n+1)).pt).obj 0}

open Selector (Compatible)
variable {I J : Type} {s : I → V P} {t : J → V Q}

def Dense (M : Marking (globes (n+1)) P) (s : I → V P) :=
  Outer.DK.Dense (C := theta n) (X := realize M) (fun i => vertex M (s i))

def paired (s : I → V P) (t : J → V Q) (ij : I × J) : V (P.prod Q) := (s ij.1,t ij.2)

theorem dense_pair (g : Compatible M N) (u : Dense M s) (v : Dense N t) :
    Dense (pairMarks M N) (paired s t) := by
  intro z
  let X := ob (C := theta n) (realize M)
  let Y := ob (C := theta n) (realize N)
  let f := (productMap M N).val (theta (n+1)).pt
  obtain ⟨i,l⟩ := u (f.app z).1
  obtain ⟨j,r⟩ := v (f.app z).2
  refine ⟨(i,j),(g.pair (theta (n+1)).pt).one ?_⟩
  have k : (times X Y).cls (vertex M (s i),vertex N (t j)) = (times X Y).cls (f.app z) :=
    (Pasting.Translation.on_equal (vertex N (t j)) (Pasting.identity (times X Y)) l).trans
      (Pasting.Translation.on_equal' (f.app z).1 (Pasting.identity (times X Y)) r)
  exact (congrArg (times X Y).cls (product_vertex (M := M) (N := N) (s i) (t j))).trans k

def Related (N : Marking (globes (n+1)) Q) (t : J → V Q) (i j : J) :=
  (ob (C := theta n) (realize N)).cls (vertex N (t i)) =
    (ob (C := theta n) (realize N)).cls (vertex N (t j))

structure Chart (M : Marking (globes (n+1)) P) (s : I → V P) where
  dense : Dense M s
  space : I → I → Space (site n)
  arrows : ∀ i j, Marking (globes n) (space i j)
  col : ∀ i j, Column M (s i) (s j) (arrows i j)
  good : ∀ i j, (col i j).Good

namespace Chart
variable (U : Chart M s) (W : Chart N t)

def prod (g : Compatible M N) (k : ∀ i j r l, Compatible (U.arrows i j) (W.arrows r l)) :
    Chart (pairMarks M N) (paired s t) where
  dense := dense_pair g U.dense W.dense
  space i j := (U.space i.1 j.1).prod (W.space i.2 j.2)
  arrows i j := pairMarks (U.arrows i.1 j.1) (W.arrows i.2 j.2)
  col i j := pair (U.col i.1 j.1) (W.col i.2 j.2)
  good i j := pair_good _ _ (U.good i.1 j.1) (W.good i.2 j.2) g (k _ _ _ _)

theorem criterion (f : Marking.Hom M N) (p : I → J)
    (q : ∀ i j, Marking.Hom (U.arrows i j) (W.arrows (p i) (p j)))
    (v : ∀ i, (f.map.val (theta (n+1)).pt).app (s i) = t (p i))
    (e : ∀ i j, Edges (U.col i j) (W.col (p i) (p j)) f (q i j)) :
    Pointwise (send f) ↔ (∀ j, ∃ i, Related N t (p i) j) ∧
      ∀ i j, Pointwise (send (q i j)) := by
  have h := Outer.DK.dense_square (send f)
    (α := fun i => vertex M (s i)) (β := fun j => vertex N (t j)) (u := p)
    (fun i => map_vertex f (v i)) (Realization.complete _) (Realization.complete _)
    U.dense W.dense
  exact h.trans (and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j =>
    hom_iff _ _ _ _ (v i) (v j) (e i j) (U.good _ _) (W.good _ _)))

end Chart

end NamedColumn
end
end WeakUnits.Theta.Positive
