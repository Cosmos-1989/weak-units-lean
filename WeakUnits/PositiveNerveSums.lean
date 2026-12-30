module
public import WeakUnits.PositiveSumShapes
public import WeakUnits.SumDiagrams

@[expose] public section

/-! # Natural preservation of disjoint unions by the positive nerve -/
namespace WeakUnits.Cells.Native.Union.Raw
open Tower (Strict)
noncomputable section
variable {I : Type} {n : Nat}
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable (X : I → Globular n)
abbrev nerve (Y : Globular n) := Y.nerve PUnit.unit

abbrev tagged := Assembly.sum (fun i => nerve (X i))

def assemble : Mor (tagged X) (nerve (sum X)) where
  val t := ⟨combine X t,fun _ _ => rfl⟩
  natural u h v := ((ι X v.1).onNerve.mor PUnit.unit).natural u h v.2

def split : Mor (nerve (sum X)) (tagged X) where
  val t := ⟨fun v => (onto X t v).choose,fun _ _ => rfl⟩
  natural := by
    intro a b k u h v
    apply inj X a
    exact (onto X a _).choose_spec.trans
      ((congrArg ((nerve (sum X)).act u h).app (onto X b v).choose_spec.symm).trans
        ((assemble X).natural u h _).symm)

theorem assemble_split : (assemble X).seq (split X) = (tagged X).id := by
  apply Mor.ext
  intro t k v
  exact inj X t (onto X t (combine X t v)).choose_spec

theorem split_assemble : (split X).seq (assemble X) = (nerve (sum X)).id := by
  apply Mor.ext
  intro t k v
  exact (onto X t v).choose_spec

theorem incidence (i : I) :
    ((ι X i).onNerve.mor PUnit.unit).seq (split X) =
      Assembly.inj (fun i => nerve (X i)) i := by
  apply Mor.ext
  intro t k v
  exact inj X t (onto X t (combine X t ⟨i,v⟩)).choose_spec

end
end WeakUnits.Cells.Native.Union.Raw
