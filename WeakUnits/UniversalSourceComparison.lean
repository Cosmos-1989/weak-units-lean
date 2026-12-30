module
public import WeakUnits.UniversalHigherExtensions

@[expose] public section

/-! # Theorem 11.2 for sources specified solely by successive free extensions -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

open Adjoin Cells.Plane.Comparison
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} {C : Fin 2 → Four.{0}}
    (b : ∀ j, AtThree.FullLabels (C j) R)

def OnTowers : Prop :=
  (∀ {O : Type} (X : Adjoin at₁ (onObjectsOnly O)) (a : ∀ j, StrictMap X.out (C j)),
    Families (X.base X.edges_atomic) (X.up₁ R) (Extension.endpoints b a)) ∧
  (∀ {O : Type} (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out)
    (a : ∀ j, StrictMap Y.out (C j)),
    Families (Y.base (faces_atomic X Y)) (up₂ X Y R) (Extension.endpoints b a)) ∧
  ∀ {O : Type} (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out)
    (Z : Adjoin at₃ Y.out) (a : ∀ j, StrictMap Z.out (C j)),
    Families (Z.base (solids_atomic X Y Z)) (up₃ X Y Z R) (Extension.endpoints b a)

theorem theorem_11_2 (u : Presents T R) (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
    (c : ∀ j, PureRows.Comparison u (b j)) : OnTowers b := by
  obtain ⟨p,f,v⟩ := PureRows.comparison_paths u k z b c
  exact ⟨fun X a => Adjoin.paths X b u.fibrant a (p _),
    fun X Y a => Adjoin.planes X Y b u.fibrant a (f _),
    fun X Y Z a => Adjoin.volumes X Y Z b u.fibrant a (v _)⟩

end
end WeakUnits.Theta.Indexed.Computads
