module
public import WeakUnits.SpatialHalves

@[expose] public section

/-! # Simultaneous transport along equivalences for every wreath shape -/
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

theorem cut_transport (k : SegalFibrant B₀.wreathSystem T) (h : i ≤ S.len) (v : j ≤ m)
    (p : Pair S i) (q : ∀ b, Can T (rim (p b).domain (side m j)) (full _)) :
    Can T (rim S (side m j)) (full _) := by
  have w : Can T (startCut S (side m j) i) (crossCut S m i) := by
    apply attach (assembly _ p) q
    intro b u e
    exact congrArg (fun z : Vtx (p b).domain.len =>
      (p b).arrow.outer.atV z.val (Nat.le_of_lt_succ z.isLt))
      (Fin.ext e : (⟨_,Nat.succ_le_succ u.1.outer.last_le⟩ : Vtx (p b).domain.len) =
        ⟨_,Nat.succ_le_succ (u.1.outer.bound 0 (Nat.zero_le _))⟩)
  exact Can.cancel k.injective (from_exact (top_side k v h))
    (w.after (spatial k S m h)) (top _)

theorem empty_case (h : S.len = 0) : Can T (rim S U) (full _) := by
  have eq : rim S U = full _ := by
    refine Part.ext fun _ => ⟨fun _ => trivial,fun _ => .inl ?_⟩
    rename_i A f z
    have := f.1.outer.last_le
    have := f.1.outer.first_le
    omega
  rw [eq]
  exact from_exact (Exact.refl _ _)

theorem interval (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (h : i ≤ 1) :
    Can T (rim S (side 1 i)) (full _) := by
  induction hn : S.len using Nat.strongRecOn generalizing S with
  | ind n ih =>
    rcases n with _|_|n
    · exact empty_case hn
    · cases S with
      | mk m f =>
        change m = 1 at hn
        subst m
        have e : Shape.mk 1 f = susp (f 0) := by
          exact congrArg (Shape.mk 1) (funext fun j => congrArg f (Subsingleton.elim j 0))
        rw [e]
        exact square k _ h
    obtain ⟨p⟩ := halves B₀ (S := S) (i := n+1) (by omega)
    apply cut_transport k (by omega) h p
    intro b
    have w : (p b).domain.len < n+2 := by
      have := (p b).width
      cases b <;> simp [size] at * <;> omega
    exact ih _ w _ rfl

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
