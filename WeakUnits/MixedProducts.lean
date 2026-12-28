module
public import WeakUnits.MixedLabels
public import WeakUnits.RealizedMaps

@[expose] public section

variable {width : Nat}

/-! # Transporting product presentations back to the original factors -/
namespace WeakUnits.Cells.Native.Labels
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Disks (globes)
open Realization (insert realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
open Arrays (LayerTest)
noncomputable section
namespace Mixed
variable {I : Type} {d n : Nat} {h : d < width}

open Assembly (stable productMap productMarks)
open Outer (CompleteSegal)
open Family.Mark (UnitPath)

variable (r : I → Piece h n)


abbrev original (i : I) := (r i).F (r i).a
abbrev given (i : I) := (r i).test.label (r i).a

variable {J : Type} (l : J → I)

def project : Marking.Hom (productMarks (fun j => marks r (l j)))
    (productMarks (fun j => original r (l j))) where
  map :=
    { val t := Pasting.Families.map (fun j => (projection r (l j)).val t)
      natural f k v := funext fun j => (projection r (l j)).natural f k (v j) }
  keep _ _ u := u

theorem covers : (project r l).Covers :=
  fun _ t e => ⟨fun j => pack r (l j) (t j),e,rfl⟩

theorem equiv : (project r l).map.Weak := by
  intro t
  refine Pasting.HEquiv.of_trivial (Pasting.TrivialFibration.of_bijective ?_ ?_)
  · intro m v w e
    exact funext fun j => congrArg (pack r (X := t) (l j)) (congrFun e j)
  intro m v
  exact ⟨fun j => pack r (l j) (v j),rfl⟩

theorem stable_labels (g : ProductCompatible (down (marks r))) :
    stable (original r) (given r) := by
  intro J l
  exact Assembly.succeeds.cover (project r l) (covers r l) (equiv r l) (together r g J l)

theorem product (g : ProductCompatible (down (marks r))) :
    ProductCompatible (original r) := by
  have p := stable_labels r g
  have k := Assembly.realizes (original r) (given r) p (complete r)
  exact (Assembly.stable_comparison (original r) (given r) (complete r)
    (fun i => (k.1 i).compare) (fun i => (k.1 i).equiv)
    (fun i => (k.1 i).square)).mpr p

end Mixed
end
end WeakUnits.Cells.Native.Labels
