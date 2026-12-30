module
public import WeakUnits.EnrichmentBoundary

@[expose] public section

/-! # The Hom family and its composition give all operations for indexed assembly -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (base binary first second pair)
open Tower.Tensor (merge project project_merge merge_project)
noncomputable section
variable {n : Nat} {X Y Z M : Model n} {t u : (theta n).Obj}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
variable {a b c : Wall O n} {i : Fin (n+1)}
abbrev models (H : O → O → Model n) := fun a : Wall O n => (hom H a).val
abbrev atPair (O : Type) (n : Nat) := fun _ : Wall O n => PUnit.unit

def data : Pack.Data (front O n).next (models H) (atPair O n) where
  op _ := operation D
  laws t := by
    constructor
    · intro i a b c d e f ab dc bc ae l m r
      cases ab with
      | low q => exact False.elim q
      | top hi x y z =>
        cases bc with
        | low q => exact False.elim q
        | top _ _ _ w =>
          have e := destination dc
          subst f
          exact associative D (x := x) (y := y) (z := z) (w := w) l m r
    · intro i j a b c d e f g h l ij ab
      have p := direction ab
      exact False.elim (Nat.not_lt_zero i.val (p ▸ (show i.val < j.val from ij)))
  natural := by
    intro t u i a b c p f k x y
    cases p with
    | low q => exact False.elim q
    | top _ l m r =>
      exact natural D (x := l) (y := m) (z := r) x y f k

abbrev Assembled := {R : Pack.Realizes (Pack.system (data D)) // Pack.Transfers R}

def assemble : Assembled D :=
  let e := Pack.exists_transfer (data D) (by omega) (by omega)
  ⟨e.choose,e.choose_spec⟩

abbrev baseModel := (assemble D).val.obj

theorem admissible : (baseModel D).Recursive :=
  (Pack.recognized (assemble D).val (assemble D).property (fun a => (hom H a).property)).recursive

end
end WeakUnits.Cells.Native.Enrichment
