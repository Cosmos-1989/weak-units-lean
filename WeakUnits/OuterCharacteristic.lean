module
public import WeakUnits.OuterOrdinalSupport

@[expose] public section

/-! # Characteristic maps for the inclusion of the initial fork in the outer horn -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}
namespace Faces
variable {d j : Nat}

def initial (m : Nat) : Hom (fork (m+1)).obj (horn m).obj where
  app t := ⟨t.val,by
    intro q
    rcases t.property with h|h
    · obtain ⟨j,w⟩ := q ⟨2,by omega⟩ (show 0 < 2 by decide)
      have e := (h j).2
      rw [w] at e
      change 2 ≤ (0 : Fin (m+2)).val+1 at e
      exact (show ¬ (2 ≤ 0+1) by decide) e
    obtain ⟨j,w⟩ := q ⟨1,by omega⟩ (show 0 < 1 by decide)
    exact h j (congrArg Fin.val w)⟩
  nat _ _ _ := rfl

def chart {u : Delta (n+2) (m+2)} (h : Face u) (l : n < m) :
    Hom (row (n+2)) (horn m).obj where
  app t := ⟨t.comp u,miss_of_lt h (by omega) t⟩
  nat _ _ _ := rfl

def cells (m : Nat) : Charts (horn m).obj :=
  fun n s => ∃ (u : Delta (n+2) (m+2)) (h : Face u) (l : n < m), chart h l = s

theorem edge {s} (c : cells m n s) :
    (first (n+1)).comp s = (forkEdge (m+1)).comp (initial m) := by
  obtain ⟨u,h,l,rfl⟩ := c
  apply Hom.ext
  intro p k t
  apply Subtype.ext
  apply Delta.ext
  intro j
  apply Fin.ext
  exact h.fixed ((Repeat.cross 0).app (t.app j)) (by simp [Repeat.cross]; omega)

theorem nonfull {u : Delta j m} (d : ¬ Full u) :
    ∃ i : Fin (m+1), 0 < i.val ∧ Miss u i.val := by
  obtain ⟨i,h⟩ := not_forall.mp d
  exact ⟨i,Classical.byContradiction fun e => h (fun a => (e a).elim),
    fun j l => h (fun _ => ⟨j,Fin.ext l⟩)⟩

theorem avoids {x : (horn m).obj.pt p k} (h : Miss x.val 1) (n : Nat) :
    Before (initial m) (cells m) n x :=
  .inl ⟨⟨x.val,.inr h⟩,rfl⟩

theorem covers (x : (horn m).obj.pt p k) : ∃ n, Before (initial m) (cells m) n x := by
  obtain ⟨i,h,t⟩ := nonfull (u := x.val) x.property
  by_cases z : i.val = 1
  · exact ⟨0,avoids (x := x) (fun j e => t j (e.trans z.symm)) _⟩
  obtain ⟨y,l⟩ := factor i t
  have a := skip (i := i) (by omega)
  cases m with
  | zero =>
    refine ⟨0,.inl ⟨⟨x.val,.inl fun j => ?_⟩,rfl⟩⟩
    have := t j
    have e : i.val ≤ 2 := Nat.le_of_lt_succ i.isLt
    change 0 ≤ (x.val.app j).val ∧ (x.val.app j).val ≤ 0+1
    omega
  | succ m =>
    exact ⟨m+1,.inr ⟨m,by omega,chart a (by omega),⟨_,a,by omega,rfl⟩,y,Subtype.ext l⟩⟩

end Faces

end Pin

end MG

end
end WeakUnits.Rezk.Kan
