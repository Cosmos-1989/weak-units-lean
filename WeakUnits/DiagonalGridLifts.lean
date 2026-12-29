module
public import WeakUnits.DiagonalAsGrid

@[expose] public section

/-! # Cylinder lifting and extension along levelwise equivalences for the diagonal right adjoint -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Tamsamani Transfer
open Tamsamani.Coordinates (ordinal)
open Rezk.Kan (Fibrant)
open Rezk.Kan
open Enriched (asSpace)
open Embedding (diagonal horizontalOp)
variable {U V : Space.{0} 1}

def piece (T : Tamsamani.Transfer.Part U) : Tamsamani.Transfer.Part (diagonal U) where
  has x := T.has x
  stable _ s _ h := T.stable (horizontalOp s) s h

theorem cylinder_lift (h : KanObject K) : Fibrant (grid (box K)) := by
  rintro _ ⟨B,T,i,rfl⟩ g b _
  obtain ⟨v,e⟩ := (Basis.kan_space h).tube (piece T) i (lower g)
  refine ⟨raise (U := cylinder B) v,?_,Tamsamani.Hom.ext fun _ => rfl⟩
  refine Eq.trans ?_ (raise_lower g)
  apply Tamsamani.Hom.ext
  intro p k x
  apply Map.ext
  intro m t
  exact Rezk.Kan.app_eq (n := 0) (p := ()) (k := m) e
    ((tube T i).obj.res (horizontalOp (Coordinates.simplex t.1)) (Coordinates.simplex t.2) x)

def rowIn (X : Pre delta) (a : Nat) :
    Tamsamani.Hom (asSpace (X.obj a)) (layer (grid X) a) :=
  ⟨fun x => x,fun _ t x => congrArg ((X.obj a).act (ordinal t)) (X.ident x).symm⟩

def rowOut (X : Pre delta) (a : Nat) :
    Tamsamani.Hom (layer (grid X) a) (asSpace (X.obj a)) :=
  ⟨fun x => x,fun _ t x => congrArg ((X.obj a).act (ordinal t)) (X.ident x)⟩

theorem row_change (i : Transform X Y) (a) (d : HEquiv (i.val a)) :
    Invertible (Rows.level (along i) a) := by
  have u : Invertible (rowOut X a) := ⟨rowIn X a,.refl _,.refl _⟩
  have v : Invertible (rowIn Y a) := ⟨rowOut Y a,.refl _,.refl _⟩
  exact (u.comp (Basis.hom_equiv d)).comp v

theorem grid_extension {i : Transform X Y} (m : SmallObject.Mono i)
    (d : ∀ t, HEquiv (i.val t)) (h : KanObject K) (f : Transform X (box K)) :
    ∃ g : Tamsamani.Hom (grid Y) (grid (box K)), (along i).comp g = along f := by
  have k : Rezk.Kan.Mono (along i) := fun p l => m p.1 l
  exact Basis.small_layerwise k (fun a => row_change i a (d a)) (cylinder_lift h) (along f)

end Total
end
end WeakUnits.Theta.Bisimplex
