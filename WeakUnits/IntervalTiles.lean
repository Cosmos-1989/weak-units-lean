module
public import WeakUnits.EdgeRetraction

@[expose] public section

/-! # The overlap face of a simplex in the interval prism -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Tile
open Repeat Axis
variable {i : Fin (m+1)} {t : Delta n 1} {u : Delta n m} {r : Nat}

def Above (r : Nat) (t : Delta n 1) (u : Delta n m) :=
  ∀ j, (t.app j).val = 1 → r ≤ (u.app j).val

def Left (i : Fin (m+1)) (t : Delta n 1) (u : Delta n m) :=
  ∀ j, (t.app j).val = 0 → (u.app j).val ≤ i.val

theorem Above.move (e : Above r t u) (v : Delta a n) : Above r (v.comp t) (v.comp u) :=
  fun j => e (v.app j)

theorem Left.move (e : Left i t u) (v : Delta a n) : Left i (v.comp t) (v.comp u) :=
  fun j => e (v.app j)

theorem divide (e : Above i.val t u) : Above (i.val+1) t u ∨ Left i t u := by
  by_cases p : Above (i.val+1) t u
  · exact .inl p
  obtain ⟨j,h⟩ := not_forall.mp p
  have w : (t.app j).val = 1 := Classical.byContradiction fun v => h (fun u => (v u).elim)
  have c := e j w
  have d : (u.app j).val = i.val := by
    have l : ¬ i.val + 1 ≤ (u.app j).val := fun l => h (fun _ => l)
    omega
  refine .inr ?_
  intro k b
  by_cases z : j ≤ k
  · have := t.mono _ _ z
    omega
  have := u.mono k j (by omega)
  omega

def tickAt (i : Fin (m+1)) : Delta (m+1) 1 where
  app j := if j.val ≤ i.val then 0 else 1
  mono _ _ _ := by split <;> split <;> first | decide | omega

def cutAt (i : Fin (m+1)) : Delta m 1 := (low i).comp (tickAt i)

def code (t : Delta n 1) (u : Delta n m) : Delta n (m+1) where
  app j := ⟨(u.app j).val+(t.app j).val,by omega⟩
  mono a b h := Nat.add_le_add (u.mono _ _ h) (t.mono _ _ h)

theorem time_code (e : Above i.val t u) (l : Left i t u) :
    (code t u).comp (tickAt i) = t := by
  apply Delta.ext
  intro j
  have a := e j
  have b := l j
  apply Fin.ext
  simp only [Delta.comp,code,tickAt]
  split <;> simp <;> omega

theorem row_code (e : Above i.val t u) (l : Left i t u) :
    (code t u).comp (dup i) = u := by
  apply Delta.ext
  intro j
  have a := e j
  have b := l j
  apply Fin.ext
  simp only [Delta.comp,code,dup]
  split <;> omega

theorem previous (e : Above (i.val+1) t u) (l : Left i t u) :
    code t u = u.comp (low i) := by
  apply Delta.ext
  intro j
  have a := e j
  have b := l j
  apply Fin.ext
  simp only [Delta.comp,code,low,Rows.skip]
  split <;> omega

theorem cut_above (i : Fin (m+1)) : Above (i.val+1) (cutAt i) (Delta.ident m) := by
  intro j
  simp only [cutAt,Delta.comp,low,Rows.skip,tickAt,Delta.ident,id]
  (repeat' split) <;> simp <;> omega

theorem tick_cross (i : Fin (m+1)) : (Repeat.cross i).comp (tickAt i) = Delta.ident 1 := by
  apply Delta.ext
  intro j
  apply Fin.ext
  simp only [Delta.comp,Repeat.cross,tickAt,Delta.ident,id]
  split <;> simp <;> omega

theorem code_cross (i : Fin (m+1)) : code (Delta.ident 1) (stay i) = Repeat.cross i := rfl

end Tile

end MG

end
end WeakUnits.Rezk.Kan
