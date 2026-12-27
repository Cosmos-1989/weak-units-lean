module
public import WeakUnits.IdentityComponents

@[expose] public section

/-! # Collapsing one marked edge and restricting along a section -/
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

theorem fibre_seq {A B D : Space.{1} n} {f : Hom A B} {g : Hom B D}
    (h : FibreMap f) (j : FibreMap g) : FibreMap (f.comp g) := by
  intro t e a b p
  obtain ⟨v,l,r⟩ := j t e (a.comp f) b p
  obtain ⟨w,s,u⟩ := h t e a v l.symm
  exact ⟨w,s,(congrArg (fun y => Hom.comp y g) u).trans r⟩

namespace Repeat
variable (i : Fin (m+1))

def weakEdge (Z : Space.{1} 1) := pullback (act Z (cross i)) (units Z)

theorem weak_closed (Z : Space.{1} 1) : Closed (weakEdge i Z) :=
  Closed.pre (units_closed Z) _

theorem collapse (d : CSS.Complete Z) (s : Saturated Z)
    (a : Hom T (layer Z (m+1))) (e : Lands (weakEdge i Z) a) :
    ∃ b : Hom T (layer Z m), Homotopic a (b.comp (act Z (dup i))) := by
  let j := a.comp (act Z (cross i))
  have h := s.deform j e
  obtain ⟨v,l,r⟩ := (act_fibration d.fibrant (cross_inj i)).moves h a rfl
  have w {k} (x : T.pt () k) : StrictAt i (v.app x) := ⟨_,app_eq l x⟩
  obtain ⟨b,k⟩ := lift_spine d (descend i v w)
  exact ⟨b,r.trans (same_spine d (match_spine i v w b k)).symm⟩

theorem dup_weak (Z : Space.{1} 1) : Lands (weakEdge i Z) (act Z (dup i)) := by
  intro p k x
  have e : (act Z (cross i)).app ((act Z (dup i)).app x) =
      (act Z (Delta.drop 1)).app ((act Z (Delta.point i)).app x) :=
    (Rows.act_comp Z _ _ x).trans ((congrArg (fun u => (act Z u).app x) (dup_cross i)).trans
      (Rows.act_comp Z _ _ x).symm)
  exact (congrArg (fun t => (units Z).has t) e).mpr (degenerate Z _)

def forgetEdge (Z : Space.{1} 1) := (incl (weakEdge i Z)).comp (act Z (low i))

def double (Z : Space.{1} 1) := land _ (dup_weak i Z)

theorem double_forget (Z : Space.{1} 1) :
    (double i Z).comp (forgetEdge i Z) = Hom.id _ := by
  apply Hom.ext
  intro p k x
  have e := Rows.act_comp Z (low i) (dup i) x
  rw [dup_low] at e
  exact e.trans (Rows.act_id x)

theorem trivial (d : CSS.Complete Z) (s : Saturated Z) : Trivial (forgetEdge i Z) := by
  have k : FibreMap (forgetEdge i Z) := fibre_seq (Closed.fibre (weak_closed i Z)) (act_fibration d.fibrant (low_inj i))
  apply k.trivial (double i Z)
  · intro B a
    obtain ⟨v,h⟩ := collapse i d s (a.comp (incl _)) (fun x => (a.app x).property)
    have q := Closed.reflect (weak_closed i Z) (a := a) (b := v.comp (double i Z)) h
    have e : (v.comp (double i Z)).comp (forgetEdge i Z) = v :=
      congrArg (Hom.comp v) (double_forget i Z)
    have u := q.post (forgetEdge i Z)
    rw [e] at u
    exact q.trans (u.symm.post (double i Z))
  rw [double_forget]
  exact .refl _

end Repeat

end MG

end
end WeakUnits.Rezk.Kan
