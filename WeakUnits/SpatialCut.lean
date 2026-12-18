module
public import WeakUnits.SpatialWindow

@[expose] public section

/-! # Spatial Segal cuts and a prescribed time face of the product -/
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

namespace Transport
open Square (pieces)
open Repetition (ground)
variable {U V : Sub (simplex m)} {G H L : Part (board S m)}

def crossCut (S : Shape C) (m i : Nat) : Part (board S m) where
  has t := t.1.outer.last ≤ i ∨ i ≤ t.1.outer.first
  stable f x h := h.imp (fun u => Nat.le_trans (x.1.outer.high _ (f.outer.bound _ _)) u)
    (fun u => Nat.le_trans u (x.1.outer.low _ (f.outer.bound _ _)))

theorem spatial (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (m) (h : i ≤ S.len) :
    Exact T (crossCut S m i) (full _) := by
  apply grid_exact
  intro P
  have a : Survives (P.proj S).outer P.Turn := by rw [P.horizontal]; exact P.x_survives
  exact portion_exact k (P.padded S) (P.proj S).outer a (a i h)

def startCut (S : Shape C) (U : Sub (simplex m)) (i : Nat) :=
  (rim S U).inter (crossCut S m i)

theorem contains_start (S : Shape C) (U : Sub (simplex m)) (i) : Contains (startCut S U i) :=
  fun e v => ⟨.inl v,by change e.1.outer.last ≤ i ∨ i ≤ e.1.outer.first; omega⟩

def instant (j : Nat) (h : j ≤ m) (n) : Arrow n m :=
  ⟨fun _ _ => j,fun _ _ => h,fun _ _ _ _ _ => Nat.le_refl _⟩

def horizontalSide (S : Shape C) (i : Nat) (h : j ≤ m) :
    Attachment (startCut S (side m j) i) (rim S (side m j))
      (fun _ : Unit => yo (C := wreath C) S) (fun _ => splitAt S (Arrow.ident S.len) i) where
  atCell _ := ⟨fun f => (f,instant j h _),fun _ _ => rfl⟩
  old _ u := u.1
  land _ _ := .inr (fun _ _ => rfl)
  boundary _ _ := ⟨And.right,fun u => ⟨.inr (fun _ _ => rfl),u⟩⟩
  cover := by
    rintro A ⟨f,t⟩ u w
    rcases u with e|v
    · exact (w (contains_start _ _ _ _ e)).elim
    exact ⟨(),f,Prod.ext rfl (Arrow.ext fun a ha => (v a ha).symm)⟩
  separate _ _ _ _ _ _ eq := congrArg (Sigma.mk ()) (congrArg Prod.fst eq)

theorem top_side (k : SegalFibrant B₀.wreathSystem T) (h : j ≤ m) (u : i ≤ S.len) :
    Exact T (startCut S (side m j) i) (rim S (side m j)) :=
  (horizontalSide S i h).exact (fun _ => split_exact k _ ⟨i,u,rfl⟩)

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
