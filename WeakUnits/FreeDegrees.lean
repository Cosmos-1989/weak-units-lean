module
public import WeakUnits.AmbientRestriction
public import WeakUnits.FreeAmbient

@[expose] public section

/-! # Exact dimension, including the zero-dimensional image, in an arbitrary free tower -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Dimension Ambient CutMaps

def ambient₀ (o : X.O) : X.Top :=
  X.k.app (X.m.app (X.l.app (x := (topGlobe 4).obj) o))

theorem inj₀ : Function.Injective X.ambient₀ := by
  intro a b h
  exact X.active₀₃.inject (x := (topGlobe 4).obj) h

theorem deg₀ (o : X.O) : degree X.T (X.ambient₀ o) = 0 := by
  refine (embedded_degree X.active₀₃ (x := (topGlobe 4).obj) o).trans ?_
  exact Nat.eq_zero_of_le_zero (least (X := discrete (theta 4) X.O)
    (x := (topGlobe 4).obj) o (Nat.zero_le _) ((topGlobe 4).arrow (disk 4 0)) o rfl)

theorem deg₁ (x : X.Arrow₁) (h : X.genuine₁ x) : degree X.T (X.ambient₁ x) = 1 := by
  refine (embedded_degree X.active₁₃ _).trans ?_
  exact (raise_degree X.L _).trans ((raise_degree (lower X.L) _).trans
    ((raise_degree (lower (lower X.L)) _).trans (genuine_degree (X.nd₁ x h))))

theorem deg₂ (x : X.Arrow₂) (h : X.genuine₂ x) : degree X.T (X.ambient₂ x) = 2 := by
  refine (embedded_degree X.active₃ _).trans ?_
  exact (raise_degree X.H _).trans
    ((raise_degree (lower X.H) _).trans (genuine_degree (X.nd₂ x h)))

theorem deg₃ (x : X.Arrow₃) (h : X.genuine₃ x) : degree X.T (X.ambient₃ x) = 3 :=
  (raise_degree X.T x).trans (genuine_degree (X.nd₃ x h))

theorem shape_degree {z : X.Top} (p : Fibre X.T z) : heightOf 4 p.shape = degree X.T z :=
  Ambient.height _ X.effective₃_four p

end FreeTower

end
end WeakUnits.Rewriting
