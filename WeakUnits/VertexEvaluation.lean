module
public import WeakUnits.MappingComparisons
public import WeakUnits.TamsamaniProducts

@[expose] public section

/-! # Vertex evaluation on a simplicial space as restriction along a monomorphism -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace VertexEvaluation
open CSS (row rowMap)
open Rows (act)
variable {X Y : Space.{1} 1}

def points (m : Nat) : Space.{0} 1 where
  pt _ _ := Fin (m+1)
  res _ _ := id
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def pick (i : Fin (m+1)) : Hom (row 0) (points m) := ⟨fun _ => i,fun _ _ _ => rfl⟩

def boundary (m : Nat) : Hom (points m) (row m) :=
  ⟨fun {p _} i => (Delta.drop p.1).comp (Delta.point i),fun _ _ _ => rfl⟩

theorem mono (m : Nat) : Mono (boundary m) :=
  fun p _ _ _ e => congrArg (fun d : Delta p.1 m => d.app 0) e

theorem at_point (i : Fin (m+1)) : (pick i).comp (boundary m) = rowMap (Delta.point i) :=
  Hom.ext fun _ => rfl

abbrev tuples (X : Space.{1} 1) (m : Nat) := product (fun _ : Fin (m+1) => layer X 0)

def evaluation (X : Space.{1} 1) (m : Nat) : Hom (layer X m) (tuples X m) where
  app t i := (act X (Delta.point i)).app t
  nat b s t := funext fun i => (act X (Delta.point i)).nat b s t

def coordinate (X : Space.{1} 1) (i : Fin (m+1)) : Hom (tuples X m) (layer X 0) :=
  proj (fun _ => layer X 0) i

def gather (X : Space.{1} 1) (m : Nat) : Hom (tuples X m) (MapSpace (points m) X) where
  app x := {
    app t := X.res (op (Delta.drop _)) t.2.2 (x t.1)
    nat b s t := (X.comp b (op (Delta.drop _)) s t.2.2 (x t.1)).symm }
  nat _ s x := Hom.ext fun t => X.comp (op (Delta.drop _)) (Op.ident (key 0)) t.2.2 s (x t.1)

theorem gather_at (X : Space.{1} 1) (i : Fin (m+1)) :
    (gather X m).comp (restrict (pick i) X) = (coordinate X i).comp (element X 0) := by
  apply Hom.ext
  intro p k x
  apply Hom.ext
  intro q l y
  exact congrArg (fun d => X.res (op d) y.2.2 (x i)) (Delta.to_zero y.1).symm

end VertexEvaluation
end
end WeakUnits.Rezk.Kan.MG
