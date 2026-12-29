module
public import WeakUnits.ObjectVertexInclusion

@[expose] public section

/-! # Weak arrows as specified paths between localized objects -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1}
namespace Vertices

variable {I : Type 1} {u v : I → C.Obj} (h : Ids C) (l : WeakLaws C)

def columnAt (a : C.Obj) (m k : Nat) :=
  column h ((objectChain C a).pull (Delta.drop m)) k

def change {a b : C.Obj} (w : C.Hom a b) (e : C.weak w) (m k : Nat) :
    Transformation (columnAt h a m k).val (columnAt h b m k).val where
  atPos _ _ := w
  weak _ _ := e
  natural _ _ := (C.left w).trans (C.right w).symm

variable (w : ∀ i, C.Hom (u i) (v i)) (e : ∀ i, C.weak (w i))

def path : Hom (cylinder (discrete I)) (CSS.presentation C) where
  app {p k} x := (CSS.insert C).app (p := p) (k := k)
    (prism (A := columnAt h (u x.2) p.1 k) (B := columnAt h (v x.2) p.1 k)
      l (change h (w x.2) (e x.2) _ _) (Rezk.same _)
      (CutMaps.thenMap (ordinalMap x.1) Rezk.time))
  nat _ _ _ := rfl

theorem start : evaluate (path h l w e) 0 = selected h u := rfl
theorem finish : evaluate (path h l w e) 1 = selected h v := rfl

include l w e in
theorem homotopic : Homotopic (selected h u) (selected h v) :=
  .edge (path h l w e)

end Vertices
end
end WeakUnits.Rezk.Kan.MG
