module
public import WeakUnits.AlternatingRigidity

@[expose] public section

/-! # Shortening a binary string that skips a positive vertex -/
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
namespace Alternating
variable {d j : Nat}

theorem shorten {s : Delta n (m+1)} (d : ¬ Full s) :
    ∃ t : Delta n m, Same s t := by
  obtain ⟨i,h,w⟩ := Faces.nonfull d
  let t : Delta n m := {
    app j := ⟨if (s.app j).val < i.val then (s.app j).val else (s.app j).val-2,by
      have := w j
      split <;> omega⟩
    mono := by
      intro a b e
      have u := w a
      have v := w b
      have := s.mono a b e
      simp only [Fin.mk_le_mk]
      split <;> split <;> omega }
  refine ⟨t,?_⟩
  intro j
  have := w j
  simp only [t]
  split <;> omega

theorem parity {t : (row m).pt p k} {s : (row n).pt p k}
    (e : (alt m).app t = (alt n).app s) : Same t s :=
  fun i => congrArg (fun g => (g i).val) e

theorem base_inj : Mono (alt 1) := by
  intro p k x y h
  apply Delta.ext
  intro i
  have := parity h i
  omega

def cells : Charts walking := fun m s => alt (m+2) = s

theorem old (t : (row (m+2)).pt p k) (d : ¬ Full t) :
    Before (alt 1) cells m ((alt (m+2)).app t) := by
  obtain ⟨s,l⟩ := shorten d
  cases m with
  | zero => exact .inl ⟨s,funext fun i => Fin.ext (l i).symm⟩
  | succ m => exact .inr ⟨m,by omega,alt _,rfl,s,funext fun i => Fin.ext (l i).symm⟩

theorem fresh (t : (row (m+2)).pt p k) (h : Full t) :
    ¬ Before (alt 1) cells m ((alt (m+2)).app t) := by
  rintro (⟨s,e⟩|⟨n,j,s,c,u,e⟩)
  · have := bound h (parity e.symm)
    omega
  change alt _ = s at c
  subst s
  have := bound h (parity e.symm)
  omega

def rank (x : Fin (m+1) → Fin 2) : Delta m (2*m+2) where
  app i := ⟨2*i.val + (x i).val,by omega⟩
  mono i j h := by
    by_cases d : i = j
    · subst j; exact Fin.le_refl _
    simp only [Fin.mk_le_mk]
    omega

theorem covers (x : walking.pt p k) : ∃ m, Before (alt 1) cells m x := by
  refine ⟨2*p.1+1,.inr ⟨2*p.1,by omega,alt _,rfl,rank x,funext ?_⟩⟩
  intro i
  apply Fin.ext
  change (2*i.val+(x i).val)%2 = (x i).val
  omega

end Alternating

end Pin

end MG

end
end WeakUnits.Rezk.Kan
