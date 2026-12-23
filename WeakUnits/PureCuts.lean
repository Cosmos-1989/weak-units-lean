module
public import WeakUnits.PureColumns
public import WeakUnits.ShortDiagram

@[expose] public section

/-! # Binary coarsenings and cuts of a pure diagram -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

namespace Profile
variable {R : Profile (n+1)} {P : Profile n}

abbrev outer (R : Profile (n+1)) : Shape (theta n) := R.shape

def slot (R : Profile (n+1)) (j : Fin R.outer.len) : Profile n :=
  ⟨_,(PureSite.Binary.slots R.pure R.tall j).1,(PureSite.Binary.slots R.pure R.tall j).2⟩

theorem positive (R : Profile (n+1)) : 0 < R.outer.len := by
  obtain ⟨i,_⟩ := R.tall
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

theorem short (l : R.outer.len ≤ 1) : ∃ P : Profile n, R = P.one := by
  obtain ⟨X,p,t⟩ := R
  change Shape (theta n) at X
  rcases Short.cases_short (S := X) l with rfl|⟨x,rfl⟩
  · obtain ⟨i,_⟩ := t
    exact Fin.elim0 i
  · obtain ⟨q,s⟩ := PureSite.Binary.slots p t (0 : Fin 1)
    exact ⟨⟨x,q,s⟩,rfl⟩

theorem unone (t : P.one.large) : P.large := fun k => t ⟨Nat.le_refl _,fun _ => k⟩

def cut (R : Profile (n+1)) (k : Nat) (l : 0 < k) (r : k < R.outer.len)
    (p : ∀ j, (theta n).hom P.shape (R.slot j).shape) :
    (theta (n+1)).hom P.two.shape R.shape :=
  test (Strings.triangle 0 k R.outer.len (Nat.le_of_lt l) (Nat.le_of_lt r) (Nat.le_refl _)) p

theorem cut_pos (k : Nat) (l : 0 < k) (r : k < R.outer.len)
    (p : ∀ j, (theta n).hom P.shape (R.slot j).shape) (m : ∀ j, (site n).has (p j)) :
    (site (n+1)).has (cut (P := P) R k l r p) := by
  refine ⟨?_,fun _ j _ => m j⟩
  change Increasing (Strings.triangle 0 k R.outer.len (Nat.le_of_lt l) (Nat.le_of_lt r) (Nat.le_refl _))
  intro i j hi hj s
  simp only [Strings.triangle]
  repeat' split
  all_goals omega

theorem cut_active (k : Nat) (l : 0 < k) (r : k < R.outer.len)
    (p : ∀ j, (theta n).hom P.shape (R.slot j).shape)
    (m : ∀ j, (Support.thetaSystem n).active (p j)) :
    (Support.thetaSystem (n+1)).active (cut (P := P) R k l r p) :=
  ⟨⟨rfl,rfl⟩,fun _ j _ => m j⟩

theorem binary (R : Profile (n+1)) (l : 1 < R.outer.len) :
    ∃ f : (theta (n+1)).hom (disk n).two.shape R.shape,
      (site (n+1)).has f ∧ (Support.thetaSystem (n+1)).active f :=
  ⟨cut (P := disk n) R 1 Nat.zero_lt_one l (fun j => (R.slot j).arrow),
    cut_pos (P := disk n) _ _ l _ (fun j => (R.slot j).pos),
    cut_active (P := disk n) _ _ l _ (fun j => (R.slot j).active)⟩

end Profile

end Native
end
end WeakUnits.Cells
