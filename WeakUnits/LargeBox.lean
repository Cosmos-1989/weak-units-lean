module
public import WeakUnits.LargePower

@[expose] public section

/-! # Two compatible maps on the sides of a rectangular extension problem -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}

def box (U : Part A) (V : Part B) : Part (prod A B) where
  has t := U.has t.1 ∨ V.has t.2
  stable b s _ h := h.imp (U.stable b s) (V.stable b s)

variable {U : Part A} {V : Part B}

abbrev Compatible (l : Hom (prod U.obj B) C) (r : Hom (prod A V.obj) C) : Prop :=
  ∀ {p k} (x : U.obj.pt p k) (y : V.obj.pt p k), l.app (x,y.val) = r.app (x.val,y)

def patch (l : Hom (prod U.obj B) C) (r : Hom (prod A V.obj) C)
    (x : A.pt p k) (y : B.pt p k) (h : U.has x ∨ V.has y) : C.pt p k :=
  if e : U.has x then l.app (⟨x,e⟩,y) else r.app (x,⟨y,h.resolve_left e⟩)

variable {lft : Hom (prod U.obj B) C} {rgt : Hom (prod A V.obj) C}
    (e : Compatible lft rgt)

theorem on_left (x : U.obj.pt p k) (y : B.pt p k) (h) :
    patch lft rgt x.val y h = lft.app (x,y) := dite_eq_left x.property

include e in

theorem on_right (x : A.pt p k) (y : V.obj.pt p k) (h) :
    patch lft rgt x y.val h = rgt.app (x,y) := by
  unfold patch
  split
  · exact e _ _
  rfl

def glue (e : Compatible lft rgt) : Hom (box U V).obj C where
  app t := patch lft rgt t.val.1 t.val.2 t.property
  nat := by
    rintro p q k l b s ⟨⟨x,y⟩,h⟩
    change U.has x ∨ V.has y at h
    change patch lft rgt (A.res b s x) (B.res b s y) _ = C.res b s (patch lft rgt x y _)
    rcases h with h|h
    · erw [on_left (lft := lft) (U.obj.res b s ⟨x,h⟩) _ (.inl (U.stable b s h)),
        on_left (lft := lft) ⟨x,h⟩ _ (.inl h)]
      exact lft.nat b s (⟨x,h⟩,y)
    erw [on_right e _ (V.obj.res b s ⟨y,h⟩) (.inr (V.stable b s h)),on_right e _ ⟨y,h⟩ (.inr h)]
    exact rgt.nat b s (x,⟨y,h⟩)

def Extends (W : Part A) (C : Space.{w} n) :=
  ∀ g : Hom W.obj C, ∃ h : Hom A C, (incl W).comp h = g

theorem extend_box (e : Compatible lft rgt) (d : Extends (box U V) C) :
    ∃ f : Hom (prod A B) C,
      (∀ {p k} (x : U.obj.pt p k) (y : B.pt p k), f.app (x.val,y) = lft.app (x,y)) ∧
      (∀ {p k} (x : A.pt p k) (y : V.obj.pt p k), f.app (x,y.val) = rgt.app (x,y)) := by
  obtain ⟨f,h⟩ := d (glue e)
  exact ⟨f,fun x y => (app_eq h ⟨(x.val,y),.inl x.property⟩).trans (on_left x y (.inl x.property)),
    fun x y => (app_eq h ⟨(x,y.val),.inr y.property⟩).trans (on_right e x y (.inr y.property))⟩

end
end WeakUnits.Rezk.Kan
