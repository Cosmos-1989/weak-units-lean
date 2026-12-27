module
public import Geometry.DeckCharts

@[expose] public section

/-! # A continuous classifying map for noncommutative edge cocycles -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Holonomy

variable {G : Type} [Group G] {m n k : ℕ}

open Pasting
open Theta.Strings (endpoints arrow_ext)
open scoped unitInterval

variable {X Y Z : Pasting.Simp}

def side (s : X.obj n) {i j : Fin (n+1)} (h : i ≤ j) : X.obj 1 :=
  X.act (endpoints i.val j.val h (Nat.le_of_lt_succ j.isLt)) s

theorem side_map (s : X.obj n) (a : Pasting.Arrow m n) {i j : Fin (m+1)} (h : i ≤ j) :
    side (X.act a s) h = side s ((simplexHom a).toOrderHom.monotone h) := by
  unfold side
  rw [X.comp]
  exact congrArg (fun t => X.act t s) (arrow_ext rfl rfl)

theorem side_one (s : X.obj 1) : side s (show (0 : Fin 2) ≤ 1 by decide) = s := by
  have e : endpoints 0 1 (by decide) (show 1 ≤ 1 by decide) = Pasting.Arrow.ident 1 :=
    arrow_ext rfl rfl
  exact (congrArg (fun t => X.act t s) e).trans (X.ident s)

structure Cocycle (X : Pasting.Simp) (G : Type) [Group G] where
  edge : X.obj 1 → G
  triangle : ∀ {n} (s : X.obj n) {i j k : Fin (n+1)} (a : i ≤ j) (b : j ≤ k),
    edge (side s (le_trans a b)) = edge (side s a) * edge (side s b)

namespace Cocycle
variable (d : Cocycle X G)

theorem idle (s : X.obj n) (i : Fin (n+1)) : d.edge (side s (le_refl i)) = 1 :=
  mul_left_cancel ((d.triangle s (le_refl i) (le_refl i)).symm.trans (mul_one _).symm)

def potentials (s : X.obj n) (j : Fin (n+1)) : G := d.edge (side s (Fin.zero_le j))

theorem initial (s : X.obj n) : d.potentials s 0 = 1 := d.idle s 0

theorem change_origin (s : X.obj n) (a : Pasting.Arrow m n) (j : Fin (m+1)) :
    d.potentials s (simplexHom a j) =
      d.potentials s (simplexHom a 0) * d.potentials (X.act a s) j := by
  unfold potentials
  rw [side_map]
  exact d.triangle s (Fin.zero_le _) _

def localMap (s : X.obj n) : C(Point n,Orbit G) :=
  ⟨proj ∘ chart (d.potentials s),cover.continuous.comp (chart _).continuous⟩

theorem restrict (s : X.obj n) (a : Pasting.Arrow m n) (p : Point m) :
    d.localMap s (StdSimplex.map (simplexHom a) p) = d.localMap (X.act a s) p := by
  change proj (chart _ _) = proj (chart _ _)
  rw [chart_map,funext (d.change_origin s a),translate,separated.map_smul]

def family : Pasting.Map X (singular (TopCat.of (Orbit G))) where
  app s := ((TopCat.of (Orbit G)).toSSetObjEquiv _).symm (d.localMap s)
  natural a s := by
    apply ((TopCat.of (Orbit G)).toSSetObjEquiv _).injective
    ext p
    exact (d.restrict s a p).symm

def detector := (adj _ _ d.family).hom

theorem formula (s : X.obj n) (p : Point n) :
    d.detector (atSimplex X s p) = proj (chart (d.potentials s) p) :=
  atSimplex_adj d.family s p

end Cocycle

end Holonomy

end
end WeakUnits.Geometry
