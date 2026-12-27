module
public import Geometry.SpecialHornLift
public import Geometry.WalkingParameter
public import Geometry.LargeDiagrams
public import WeakUnits.AlternatingRank

@[expose] public section

/-! # The alternating simplex and restrictions along repeated colours -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open Tamsamani (Delta)
open Large (simplex delta)
open Rezk.Kan.Rows (skip)
open Rezk.Kan.MG.Pin (Full)
open Rezk.Kan.MG.Pin.Alternating (Same rigid shorten rank)
open SimplicialHo (interval arc)
namespace Alternating
variable {k l r : ℕ}

def zig (n : ℕ) : interval.{u} _⦋n⦌ := ⟨fun i => ⟨i.val % 2,by omega⟩⟩

def cut (X : SSet.{u}) (s : Delta k m) (x : X _⦋m⦌) : X _⦋k⦌ :=
  X.map (simplex s).op x

theorem cut_id (x : X _⦋n⦌) : cut X (Delta.ident n) x = x :=
  ConcreteCategory.congr_hom (X.map_id (op ⦋n⦌)) x

theorem cut_comp (s : Delta l k) (t : Delta k m) (x : X _⦋m⦌) :
    cut X s (cut X t x) = cut X (s.comp t) x :=
  (ConcreteCategory.congr_hom (X.map_comp (simplex t).op (simplex s).op) x).symm

theorem cut_map (p : X ⟶ Y) (s : Delta k m) (x : X _⦋m⦌) :
    p.app _ (cut X s x) = cut Y s (p.app _ x) :=
  ConcreteCategory.congr_hom (p.naturality (simplex s).op) x

theorem simplex_skip (i : Fin (n+2)) : simplex (skip i) = SimplexCategory.δ i := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
  change (skip i).app j = i.succAbove j
  apply Fin.ext
  change (if j.val < i.val then j.val else j.val+1) = _
  split
  · rename_i h
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  rename_i h
  erw [Fin.succAbove_of_le_castSucc i j (show i.val ≤ j.val from Nat.le_of_not_lt h)]
  rfl

theorem cut_face (i : Fin (n+2)) (x : X _⦋n+1⦌) :
    cut X (skip i) x = X.δ i x := by
  rw [cut, simplex_skip]
  rfl

theorem cut_zig {s : Delta k m} {t : Delta k n} (e : Same s t) :
    cut interval.{u} s (zig m) = cut interval t (zig n) :=
  ULift.ext (funext fun j => Fin.ext (e j))

theorem cut_rank (x : interval.{u} _⦋m⦌) :
    cut interval (rank x.down) (zig _) = x := by
  apply ULift.ext
  funext j
  apply Fin.ext
  change (2*j.val+(x.down j).val)%2 = (x.down j).val
  omega

def Consistent (X : SSet.{u}) (x : X _⦋n⦌) :=
  ∀ {m : ℕ} (s t : Delta m n), Same s t → cut X s x = cut X t x

theorem start (x : X _⦋1⦌) : Consistent X x := by
  intro m s t h
  have a : s = t := Delta.ext fun j => by
    have := h j
    omega
  rw [a]

theorem not_full (j : Fin (n+2)) (h : j ≠ 0) : ¬ Full (skip j) := by
  intro e
  obtain ⟨b,r⟩ := e j (Fin.pos_of_ne_zero h)
  have t := congrArg Fin.val r
  simp only [skip] at t
  split at t <;> omega

def compressed (j : Fin (n+2)) (h : j ≠ 0) : Delta n n :=
  (shorten (not_full j h)).choose

theorem compressed_parity (j : Fin (n+2)) (h : j ≠ 0) :
    Same (skip j) (compressed j h) := (shorten (not_full j h)).choose_spec

end Alternating
end
end WeakUnits.Geometry.Joyal
