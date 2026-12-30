module
public import WeakUnits.EnrichedAssemblyFunctor
public import WeakUnits.CellSourceComparison

@[expose] public section

/-! # Weak equivalence laws and comparison arrows in the enriched category -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Extraction (enriched category encode)
open ModelFor.RowProduct (width)
open Extraction (onMap revertMap on_revert revert_on)
variable {A B C D : Category n} {M : Model n} {t : (theta n).Obj}
open Ordinary (RelFun Change LocalizedInverses)
open Rezk.Kan
open CellModel (recursive_laws)
theorem laws (n : Nat) : Rezk.WeakLaws (relative n) where
  compose {a b c f g} p q := by
    apply (detects (f.seq g)).mp
    erw [maps_seq f g]
    exact (recursive_laws (n+1)).compose (a := built a) (b := built b) (c := built c)
      (f := onFunctor f) (g := onFunctor g) ((detects f).mpr p) ((detects g).mpr q)
  cancel {a b c f g} q d := by
    have u := (detects (f.seq g)).mpr d
    erw [maps_seq f g] at u
    exact (detects f).mp ((recursive_laws (n+1)).cancel (a := built a) (b := built b) (c := built c)
      (f := onFunctor f) (g := onFunctor g) ((detects g).mpr q) u)

theorem identities (n : Nat) : MG.Ids (relative n) := by
  intro X
  apply (detects (Functor.id X)).mp
  erw [maps_id X]
  exact Globular.identities (n+1) (built X)

theorem target_weak (C : Category n) : (fromInput C).DK := by
  refine ⟨?_,back_dk C⟩
  intro y
  obtain ⟨x,e⟩ := (show (Functor.id C).DK from identities n C).1 y
  exact ⟨x,(iso_iff x y).mpr e⟩

theorem target_natural (F : Functor A B) :
    F.seq (fromInput B) = (fromInput A).seq (conjugate F) := by
  unfold conjugate
  rw [← Functor.seq_assoc,from_to,Functor.id_seq]

def target (n : Nat) :
    Change (.identity (relative n)) ((reverse n).follow (Extraction.functor n)) where
  val := fromInput
  weak := target_weak
  natural f := by
    change f.seq (fromInput _) = (fromInput _).seq (onMap (onFunctor f))
    erw [square f]
    exact target_natural f

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
