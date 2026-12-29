module
public import WeakUnits.ConsecutiveChains

@[expose] public section

/-! # Reconstructing large nerve strings from their adjacent maps -/
namespace WeakUnits.Rezk.Kan.MG.Chain
open Ordinary (Relative RelFun)
noncomputable section
variable {A B : Relative.{1,0}} {m : Nat}

abbrev edges (x : Chain A m) : Route.Links A x.point :=
  fun i => x.arrow (show i.castSucc ≤ i.succ from Nat.le_succ _)

def join (p : Fin (m+1) → A.Obj) (e : Route.Links A p) : Chain A m :=
  (Labelled.join (A := A) (U := p) id e).forget

theorem adjacent (p : Fin (m+1) → A.Obj) (e : Route.Links A p) (i : Fin m) :
    (join p e).edges i = e i := Route.adjacent e i

def tautological (x : Chain A m) : Labelled A x.point m :=
  ⟨id,x.arrow,x.unit,x.law⟩

theorem rebuild (x : Chain A m) : join x.point x.edges = x :=
  congrArg Labelled.forget x.tautological.rebuild

theorem by_edges {x y : Chain A m} (p : x.point = y.point)
    (q : ∀ i, HEq (x.edges i) (y.edges i)) : x = y := by
  have r := x.rebuild
  have s := y.rebuild
  cases x
  cases y
  dsimp only at p
  subst_vars
  rw [← r,← s]
  exact congrArg (join (A := A) _) (funext fun i => eq_of_heq (q i))

def map (F : RelFun A B) (x : Chain A m) : Chain B m :=
  (onOrdinary F).app (p := (m,())) (k := 0) x

theorem map_join (F : RelFun A B) (p : Fin (m+1) → A.Obj) (e : Route.Links A p) :
    map F (join p e) = join (F.obj ∘ p) (fun j => F.map (e j)) := by
  apply by_edges
  · rfl
  intro i
  exact heq_of_eq ((congrArg F.map (adjacent p e i)).trans (adjacent (A := B) (F.obj ∘ p) (fun j => F.map (e j)) i).symm)

end
end WeakUnits.Rezk.Kan.MG.Chain
