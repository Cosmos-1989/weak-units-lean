module
public import WeakUnits.HorizontalNerve

@[expose] public section

/-! # Comparison of diagonal evaluation with the identity through the minimum grid -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Axis
open CutMaps.Nerve (ordinal)
open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}} {Z : Space.{1} 1} {K : Space.{1} 0}

def choose (d : Axis) (i j : Fin (n+1)) : Fin (n+1) :=
  match d with
  | ver => i
  | hor => j

def index (d : Axis) (t : Delta n 1) (i j : Fin (n+1)) : Fin (n+1) :=
  if (t.app j).val = 0 then (if i ≤ j then i else j) else choose d i j

theorem index_mono (d : Axis) (t : Delta n 1) {i j u v : Fin (n+1)}
    (a : i ≤ u) (b : j ≤ v) : index d t i j ≤ index d t u v := by
  have h := t.mono _ _ b
  unfold index
  cases d <;> simp only [choose] <;> (repeat' split) <;> omega

theorem index_natural (d : Axis) (u : Delta m n) (t : Delta n 1) (i j : Fin (m+1)) :
    u.app (index d (u.comp t) i j) = index d t (u.app i) (u.app j) := by
  have w : u.app (if i ≤ j then i else j) =
      (if u.app i ≤ u.app j then u.app i else u.app j) := by
    by_cases h : i ≤ j
    · rw [ite_eq_left h,ite_eq_left (u.mono _ _ h)]
    rw [ite_eq_right h]
    have e := u.mono j i (by omega)
    split <;> omega
  unfold index
  simp only [Delta.comp]
  by_cases h : (t.app (u.app j)).val = 0
  · simp only [h,ite_true,w]
  simp only [h,ite_false]
  cases d <;> rfl

def rewire (x : Grid C (ordinal n) (ordinal n)) (d : Axis) (t : Delta n 1) :
    Grid C (ordinal n) (ordinal n) where
  val := {
    atPos i j := x.val.atPos (index d t i j) j
    act a b := x.val.act (index_mono d t a b) b
    unit _ _ := x.val.unit _ _
    law _ _ _ _ := x.val.law _ _ _ _ }
  property _ _ := x.property _ _

theorem rewire_natural (x : Grid C (ordinal n) (ordinal n))
    (d : Axis) (t : Delta n 1) (u : Delta m n) :
    rewire (pull (ordinalMap u) (ordinalMap u) x) d (u.comp t) =
      pull (ordinalMap u) (ordinalMap u) (rewire x d t) := by
  let H (z : Fin (m+1) → Fin (m+1) → Fin (n+1))
      (p : ∀ {i j a b}, i ≤ a → j ≤ b → z i j ≤ z a b) :
      Grid C (ordinal m) (ordinal m) :=
    ⟨⟨fun i j => x.val.atPos (z i j) (u.app j),fun a b => x.val.act (p a b) (u.mono _ _ b),
      fun _ _ => x.val.unit _ _,fun _ _ _ _ => x.val.law _ _ _ _⟩,fun _ _ => x.property _ _⟩
  have e : (fun i j => u.app (index d (u.comp t) i j)) =
      (fun i j => index d t (u.app i) (u.app j)) :=
    funext fun i => funext (index_natural d u t i)
  have congr (a b) (h : a = b) (v w) : H a v = H b w := by subst b; rfl
  exact congr _ _ e (fun a b => u.mono _ _ (index_mono _ _ a b))
    (fun a b => index_mono _ _ (u.mono _ _ a) (u.mono _ _ b))

def deformation (C : Relative.{1,0}) (d : Axis) : Hom (prod (block hor 1) (diag C)) (diag C) :=
  ⟨fun x => rewire x.2 d x.1,fun b _ x => rewire_natural x.2 d x.1 b.1⟩

end MG

end
end WeakUnits.Rezk.Kan
