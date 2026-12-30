module
public import Geometry.ComponentProductMaps
public import WeakUnits.IntrinsicBoundaryMatching

@[expose] public section

/-! # Witnessing products by individual labelled diagrams in the original pullback -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary
noncomputable section
variable {B B' : (strict 3).Obj} {T U : Pre (theta 4)}
  (a : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
  (b : Transform (N (n := 3) B').const (U.pull (Reduction.top 3).i))
  (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T)
  (f' : SegalFibrant (Support.thetaSystem 4) U) (k' : (topRim 3).ZeroFibres U)
open Prescribed (apex piece classify globe)
variable {i : Fin 4} {p q r : Ends B}
open StrictTower.Globes (forkShape forkLeg)

abbrev Witnesses (i : Fin 4) :=
  ((apex a).obj (op (forkShape 4 4 i.val))) _⦋0⦌

def leg (i : Fin 4) (t : Witnesses a i) (s : Strings.Side) :=
  ((apex a).map (opHom (forkLeg 4 4 i.val s))).app (op ⦋0⦌) t

/-- A simultaneous witness before taking components. The three
specified classes are compared in the coproduct over parallel pairs. -/
def Diagram (i : Fin 4) (c : Parts a p) (d : Parts a q) (u : Parts a r) : Prop :=
  ∃ t : Witnesses a i,
    π₀.mk (X := Prescribed.top a) (leg a i t .fst) = (classify a p.pair c).val ∧
    π₀.mk (X := Prescribed.top a) (leg a i t .snd) = (classify a q.pair d).val ∧
    π₀.mk (X := Prescribed.top a) (leg a i t .out) = (classify a r.pair u).val

theorem diagram_iff (i : Fin 4) (c : Parts a p) (d : Parts a q) (u : Parts a r) :
    Diagram a i c d u ↔ Globes.Joins 4 4 i.val (Prescribed.nerve a)
      (classify a p.pair c).val (classify a q.pair d).val (classify a r.pair u).val := by
  erw [Globes.joins_iff (Nat.le_refl 4) i.isLt]
  constructor
  · rintro ⟨t,l,m,n⟩
    exact ⟨π₀.mk (X := (apex a).obj (op (forkShape 4 4 i.val))) t,l,m,n⟩
  rintro ⟨t,l,m,n⟩
  obtain ⟨v,rfl⟩ := π₀.mk_surjective (X := (apex a).obj (op (forkShape 4 4 i.val))) t
  exact ⟨v,l,m,n⟩

theorem diagram_product (i : Fin 4) (c : Parts a p) (d : Parts a q) (u : Parts a r) :
    Diagram a i c d u ↔ Globes.productAt 4 4 i.val (four a f k)
      (fibre a f k p c).val (fibre a f k q d).val (fibre a f k r u).val :=
  (diagram_iff a i c d u).trans ((ambient a f k).eval_product (Nat.le_refl 4) i.isLt).symm

theorem compose_diagram (h : Ends.Product i p q r) (c : Parts a p) (d : Parts a q) (u : Parts a r) :
    compose a f k ((rule_iff _).mpr h) c d = u ↔ Diagram a i c d u :=
  (compose_iff a f k _ _ _ _).trans (diagram_product a f k i c d u).symm

include f k in
theorem prescribed_iff (i : Fin 4) (r : Ends B) (c : Parts a p) (d : Parts a q) :
    (∃! u : Parts a r, Diagram a i c d u) ↔ Ends.Product i p q r := by
  constructor
  · rintro ⟨u,v,_⟩
    exact (rule_iff (skeleton a f k)).mp (rule_of_product ((diagram_product a f k i c d u).mp v))
  intro h
  exact ⟨_,(compose_diagram a f k h c d _).mp rfl,
    fun u v => ((compose_diagram a f k h c d u).mpr v).symm⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched
