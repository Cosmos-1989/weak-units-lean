module
public import WeakUnits.GridChart
public import WeakUnits.Weight

@[expose] public section

/-! # A relative filtration of the product by the ranks of its staircases -/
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

variable (U : Part (board S m))

def layer (U : Part (board S m)) (r : Nat) : Part (board S m) where
  has p := U.has p ∨ ∃ P : Walk S.len m, P.rank < r ∧ P.Fits p.1.outer p.2
  stable f p h := by
    rcases h with z|⟨P,l,e⟩
    · exact .inl (U.stable f z)
    exact .inr ⟨P,l,fun a ha => e _ (f.outer.bound a ha)⟩

def borders (P : Walk S.len m) : Part (yo (C := wreath C) (P.shape S)) where
  has g := U.has ((P.chart S).app g)
  stable f g h := (congrArg U.has ((P.chart S).natural f g)).mpr (U.stable f h)

def prior (P : Walk S.len m) := (borders U P).union (faces (P.shape S) P.Turn)

theorem previous {P : Walk S.len m} (a : P.rank = r) (g : Hom A (P.shape S)) :
    (layer U r).has ((P.chart S).app g) ↔ (prior U P).has g := by
  refine or_congr Iff.rfl ?_
  change (∃ Q : Walk S.len m, Q.rank < r ∧
    Q.Fits (g.outer.comp (P.proj S).outer) (g.outer.comp P.y)) ↔ _
  rw [P.horizontal]
  exact Walk.earlier a

theorem minimal {P Q : Walk S.len m} {g : Hom A (P.shape S)} (a : ¬ (prior U P).has g)
    (l : Q.rank ≤ P.rank) (e : Q.Fits (mul g (P.proj S)).outer (g.outer.comp P.y)) : P = Q := by
  apply Walk.Le.eq _ l
  apply Walk.turns_le
  intro i hi b
  have v : ∃ j hj, g.outer.atV j hj = i := by
    apply Classical.byContradiction
    exact fun z => a (.inr ⟨i,hi,b,fun j hj q => z ⟨j,hj,q⟩⟩)
  obtain ⟨j,hj,rfl⟩ := v
  change Q.Fits (g.outer.comp (P.proj S).outer) _ at e
  rw [P.horizontal] at e
  exact Nat.le_of_eq (e.index j hj hi (Walk.coordinates g.outer j hj)).symm

def next (r : Nat) : Attachment (layer U r) (layer U (r+1))
    (fun i : {P : Walk S.len m // P.rank = r} => yo (C := wreath C) (i.val.shape S))
    (fun i => prior U i.val) where
  atCell i := i.val.chart S
  old _ h := h.imp_right fun ⟨P,p,g⟩ => ⟨P,Nat.lt_succ_of_lt p,g⟩
  land i g := .inr ⟨i.val,Nat.lt_succ_of_le (Nat.le_of_eq i.property),i.val.hits S g⟩
  boundary i g := previous U i.property g
  cover := by
    rintro A ⟨f,t⟩ h z
    rcases h with w|⟨P,l,e⟩
    · exact (z (.inl w)).elim
    have h : ¬ P.rank < r := fun v => z (.inr ⟨P,v,e⟩)
    exact ⟨⟨P,by omega⟩,P.contains S f t e⟩
  separate := by
    rintro A ⟨P,h⟩ ⟨Q,q⟩ f g u _ z
    have ht := Q.hits S g
    change Q.Fits ((Q.chart S).app g).1.outer ((Q.chart S).app g).2 at ht
    rw [← z] at ht
    obtain rfl := minimal U u (show Q.rank ≤ P.rank by omega) ht
    have w := P.mono S z
    subst g
    rfl

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
