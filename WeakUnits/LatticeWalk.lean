module
public import WeakUnits.StaircaseFaces

@[expose] public section

/-! # Staircases through an arbitrary monotone list of lattice points -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

theorem max_in (P : Nat → Prop) (n : Nat) (e : ∃ b, b ≤ n ∧ P b) :
    ∃ a, a ≤ n ∧ P a ∧ ∀ b, b ≤ n → P b → b ≤ a := by
  induction n with
  | zero =>
    obtain ⟨b,h,v⟩ := e
    exact ⟨b,h,v,fun _ t _ => by omega⟩
  | succ n ih =>
    by_cases y : P (n+1)
    · exact ⟨_,Nat.le_refl _,y,fun _ t _ => t⟩
    have k : ∀ b, b ≤ n+1 → P b → b ≤ n := by
      intro b t v
      have : b ≠ n+1 := fun w => y (w ▸ v)
      omega
    obtain ⟨a,l,h⟩ := e
    obtain ⟨b,u,p,w⟩ := ih ⟨a,k _ l h,h⟩
    exact ⟨b,Nat.le.step u,p,fun a t v => w a (k _ t v) v⟩

structure Walk (d m : Nat) where
  x : Arrow (d+m) d
  y : Arrow (d+m) m
  sum : ∀ i h, x.atV i h + y.atV i h = i

namespace Walk
variable (P Q : Walk d m) (f : Arrow k d) (t : Arrow k m)

def Fits : Prop := ∀ i h, P.y.atV (f.atV i h + t.atV i h)
    (Nat.add_le_add (f.bound _ _) (t.bound _ _)) = t.atV i h

def constrains (a b : Nat) : Prop :=
  b ≤ a-d ∨ ∃ i h, b ≤ t.atV i h ∧ b ≤ a-f.atV i h

theorem peak_value (a : Nat) (ha : a ≤ d+m) :
    ∃ b, b ≤ m ∧ constrains f t a b ∧ ∀ c, constrains f t a c → c ≤ b := by
  obtain ⟨b,w,h,q⟩ := max_in (constrains f t a) m ⟨0,Nat.zero_le _,.inl (Nat.zero_le _)⟩
  refine ⟨b,w,h,fun c l => q c ?_ l⟩
  rcases l with v | ⟨i,p,g,_⟩
  · omega
  exact Nat.le_trans g (t.bound _ _)

def atTime (a) (h : a ≤ d+m) := (peak_value f t a h).choose

theorem driven (a ha) : constrains f t a (atTime f t a ha) := (peak_value f t a ha).choose_spec.2.1

theorem below (ha : a ≤ d+m) (u : constrains f t a b) :
    b ≤ atTime f t a ha := (peak_value f t a ha).choose_spec.2.2 _ u

theorem before (a ha) : atTime f t a ha ≤ a := by
  rcases driven f t a ha with h|⟨i,u,_,k⟩ <;> omega

def through (f : Arrow k d) (t : Arrow k m) : Walk d m where
  x := {
    atV := fun a ha => a - atTime f t a ha
    bound := fun a ha => by
      have := below f t ha (b := a-d) (.inl (Nat.le_refl _))
      omega
    mono := by
      intro a b ha hb w
      have r : atTime f t b hb - (b-a) ≤ atTime f t a ha := by
        apply below
        rcases driven f t b hb with v|⟨i,l,p,q⟩
        · exact .inl (by omega)
        exact .inr ⟨i,l,by omega,by omega⟩
      have := before f t a ha
      omega }
  y := {
    atV := atTime f t
    bound := fun a ha => (peak_value f t a ha).choose_spec.1
    mono := by
      intro a b ha hb w
      apply below
      rcases driven f t a ha with v|⟨i,l,p,q⟩
      · exact .inl (by omega)
      exact .inr ⟨i,l,p,by omega⟩ }
  sum a ha := Nat.sub_add_cancel (before f t a ha)

theorem covers : (through f t).Fits f t := by
  intro a ha
  let i := f.atV a ha + t.atV a ha
  have hi : i ≤ d+m := Nat.add_le_add (f.bound _ _) (t.bound _ _)
  refine Nat.le_antisymm ?_ (below f t hi (.inr ⟨a,ha,Nat.le_refl _,by simp [i]⟩))
  change atTime f t i hi ≤ t.atV a ha
  rcases driven f t i hi with q|⟨j,u,p,q⟩
  · have := f.bound a ha
    have ueq : i = f.atV a ha + t.atV a ha := rfl
    omega
  rcases Nat.le_total j a with g|g
  · exact Nat.le_trans p (t.mono _ _ _ _ g)
  have := f.mono _ _ ha u g
  have ueq : i = f.atV a ha + t.atV a ha := rfl
  omega
end Walk

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
