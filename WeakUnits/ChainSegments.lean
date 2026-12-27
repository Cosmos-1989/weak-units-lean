module
public import WeakUnits.LocalizedHoms

@[expose] public section

/-! # One-edge strings and their functoriality -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {A B : Relative.{1,0}} {a b : A.Obj} {n k m : Nat}

theorem chain_ext {x y : Chain A n} (v : x.point = y.point)
    (e : ∀ {i j} (h : i ≤ j), HEq (x.arrow h) (y.arrow h)) : x = y := by
  cases x
  cases y
  dsimp at v e
  subst_vars
  cases funext fun i => funext fun j => funext fun h => eq_of_heq (e (i := i) (j := j) h)
  rfl

def ends (a b : A.Obj) (i : Fin 2) : A.Obj := if i.val = 0 then a else b

def segmentMap (f : A.Hom a b) : ∀ {i j : Fin 2}, i ≤ j →
    A.Hom (ends (A := A) a b i) (ends (A := A) a b j)
  | 0, 0, _ => A.one a
  | 0, 1, _ => f
  | 1, 0, h => False.elim (by omega)
  | 1, 1, _ => A.one b

theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by omega

def segment (f : A.Hom a b) : Chain A 1 where
  point := ends (A := A) a b
  arrow := segmentMap (A := A) f
  unit i := by rcases two i with rfl|rfl <;> rfl
  law := by
    intro i j k h l
    rcases two i with rfl|rfl <;> rcases two j with rfl|rfl <;>
      rcases two k with rfl|rfl <;> first
        | exact A.left _
        | exact A.right _
        | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)
        | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) l)

theorem recover (x : Chain A 1) :
    segment (A := A) (x.arrow (show (0 : Fin 2) ≤ 1 by decide)) = x := by
  apply chain_ext
  · funext i
    rcases two i with rfl|rfl <;> rfl
  intro i j h
  rcases two i with rfl|rfl <;> rcases two j with rfl|rfl
  · exact heq_of_eq (x.unit 0).symm
  · rfl
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)
  · exact heq_of_eq (x.unit 1).symm

theorem segment_natural (F : RelFun A B) (f : A.Hom a b) (k : Nat) :
    (onOrdinary F).app (p := edge) (k := k) (segment (A := A) f) =
      segment (A := B) (F.map f) :=
  (recover _).symm

end
end WeakUnits.Rezk.Kan.MG
