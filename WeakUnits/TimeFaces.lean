module
public import WeakUnits.GridSegal

@[expose] public section

/-! # Deleting entire time slices from a product -/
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

def towards (S : Shape C) (f : Arrow k m) : NatMap (board S k) (board S m) where
  app t := (t.1,t.2.comp f)
  natural _ _ := rfl

def wall (n j : Nat) : Pasting.Sub (simplex n) where
  has t := misses t j
  stable f _ h a ha := h _ (f.bound a ha)

def thick (n i : Nat) (J : Nat → Prop) : Pasting.Sub (simplex n) where
  has t := (timeCut n i).has t ∨ ∃ j, j ≤ n ∧ J j ∧ misses t j
  stable f _ h := h.imp (fun u => (timeCut n i).stable f u)
    (fun ⟨b,l,w,r⟩ => ⟨b,l,w,fun a ha => r _ (f.bound a ha)⟩)

theorem trace_thick {f : Arrow n m} (is : Increasing f) (d : misses f j)
    (w : ∀ a, a ≤ m → a ≠ j → ∃ r h, f.atV r h = a) (p : i ≤ n) (t : Arrow k n) :
    (thick m (f.atV i p) (without J j)).has (t.comp f) ↔
      (thick n i (traced f J)).has t := by
  have o {a b} (wa : a ≤ n) (wb : b ≤ n) :
      f.atV a wa ≤ f.atV b wb ↔ a ≤ b :=
    ⟨fun h => Nat.le_of_not_gt (fun g => Nat.not_lt_of_ge h (is _ _ _ _ g)),f.mono _ _ _ _⟩
  refine or_congr (or_congr (o _ _) (o _ _)) ⟨?_,?_⟩
  · rintro ⟨a,l,⟨u,v⟩,z⟩
    obtain ⟨s,r,rfl⟩ := w a l v
    exact ⟨s,r,⟨r,u⟩,(miss_comp is r).mp z⟩
  rintro ⟨s,r,⟨_,u⟩,z⟩
  exact ⟨_,f.bound s r,⟨u,d _ _⟩,(miss_comp is r).mpr z⟩

theorem enlarge_time (S : Shape C) (v : j ≤ m) (w : J j) :
    (timePart S (thick m i (without J j))).union (timePart S (wall m j)) =
    timePart S (thick m i J) := by
  apply Part.ext
  rintro A ⟨f,t⟩
  constructor
  · rintro ((h|⟨b,g,u,l⟩)|e)
    · exact .inl h
    · exact .inr ⟨b,g,u.1,l⟩
    exact .inr ⟨j,v,w,e⟩
  rintro (g|⟨a,z,h,l⟩)
  · exact .inl (.inl g)
  by_cases d : a = j
  · subst a
    exact .inr l
  exact .inl (.inr ⟨a,z,⟨h,d⟩,l⟩)

theorem trim_onto (e : j ≤ n+1) (a : Nat) (w : a ≤ n+1) (h : a ≠ j) :
    ∃ b hb, (trim n j).atV b hb = a := by
  refine ⟨if a < j then a else a-1,by split <;> omega,?_⟩
  simp only [trim]
  split <;> (try split) <;> omega

def glueTime (S : Shape C) (J : Nat → Prop) (e : j ≤ n+1) (p : i ≤ n) :
    let U := timePart S (thick (n+1) ((trim n j).atV i p) (without J j))
    let V := timePart S (thick n i (traced (trim n j) J))
    Attachment U (U.union (timePart S (wall (n+1) j))) (fun _ : Unit => board S n) (fun _ => V) :=
  { atCell := fun _ => towards S (trim n j)
    old := Part.left _ _
    land := fun _ g => .inr (fun a ha => evades _ _ _ (g.2.bound a ha))
    boundary := fun _ g => trace_thick (inc _ _) (evades _ _) (trim_onto e) p g.2
    cover := by
      intro A g h l
      obtain ⟨w,y⟩ := through e (v := g.2) (Or.resolve_left h l)
      exact ⟨(),(g.1,w),Prod.ext rfl y⟩
    separate := by
      rintro A ⟨⟩ ⟨⟩ f g _ _ h
      refine Sigma.ext rfl (heq_of_eq (Prod.ext (congrArg (fun z : (board S (n+1)).obj A => z.1) h) ?_))
      apply Arrow.ext
      exact fun a ha => (inc n j).mono (hi := f.2.bound a ha) (hj := g.2.bound a ha)
        (congrArg (fun z : (board S (n+1)).obj A => z.2.atV a ha) h) }

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
