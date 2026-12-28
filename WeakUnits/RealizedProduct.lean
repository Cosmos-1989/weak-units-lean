module
public import WeakUnits.RealizedCoproduct
public import WeakUnits.TableProducts

@[expose] public section

/-! # Projection comparison for arbitrary families satisfying the product mapping property -/

namespace WeakUnits.Theta.Positive.Assembly
open Site
open Disks (globes)
open Outer (CompleteSegal)
open Realization (Pointwise realize insert send)
noncomputable section
variable {n : Nat} {I J : Type} {P Q : Space (site n)}
  {E F : I → Space (site n)} {D : J → Space (site n)}
  {X Y : Pre (theta n)} {M : Marking (globes n) P}

namespace Product
variable (A : ∀ i, Marking (globes n) (E i))

def projection (i : I) : Marking.Hom (productMarks A) (A i) :=
  ⟨proj E i,fun _ _ h => h i⟩

abbrev terms (i : I) := realize (A i)
abbrev joint := fullProd (terms A)

def compare : Transform (realize (productMarks A)) (joint A) :=
  gather (fun i => send (projection A i))

theorem on_term (i : I) :
    (compare A).thenMap (project (terms A) i) = send (projection A i) := rfl

theorem on_labels :
    (insert (productMarks A)).seq (arrow (site n) (compare A)) =
      productMap (fun i => insert (A i)) := by
  apply Mor.ext
  intro x m t
  exact funext fun i => congrArg (fun g => (Mor.val g x).app (m := m) t)
    (Realization.natural (projection A i))

theorem complete : CompleteSegal (joint A) :=
  Assembly.complete fun i => Realization.complete (A i)

theorem iff_succeeds : Pointwise (compare A) ↔
    succeeds (productMarks A) (productMap (fun i => insert (A i))) := by
  have h := valid_product A (fun i => insert (A i)) (fun i => Realization.marked (A i))
    (fun i => Realization.complete (A i))
  exact (Realization.pointwise_iff (productMarks A) (complete A) h (on_labels A)).trans
    ⟨fun p => ⟨h,p⟩,fun p => p.choose_spec⟩

theorem pointwise (k : Rect.Prolong.Tables.ProductCompatible A) (a : J → I) :
    Pointwise (compare (fun j => A (a j))) :=
  (iff_succeeds _).mpr (k J a)

theorem all : Rect.Prolong.Tables.ProductCompatible A ↔
    ∀ (K : Type) (a : K → I), Pointwise (compare (fun j => A (a j))) :=
  ⟨fun k _ => pointwise A k,fun h J a => (iff_succeeds _).mp (h J a)⟩

end Product

end
end WeakUnits.Theta.Positive.Assembly
