module
public import WeakUnits.MissingFaces

@[expose] public section

/-! # Representability of a face after erasing a redundant copy of an outer vertex -/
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

def Survives (p : Arrow n m) (J : Nat → Prop) := ∀ a, a ≤ m → Keeps p J a

theorem Survives.onto {p : Arrow n m} (h : Survives p J) : Surj p :=
  Ordinal.occurs_iff.mpr fun a l =>
    let ⟨b,t,r,_⟩ := h a l
    ⟨b,t,r⟩

theorem compose_omit {r : Hom E A} {p : Hom A S} (u : Padded p) (v : Padded (mul r p))
    (b : Increasing r.outer) (d : misses r.outer j)
    (cover : ∀ {m} (a : Arrow m A.len), misses a j → ∃ w, Arrow.comp w r.outer = a) :
    Omit r j := by
  refine ⟨b,d,?_,?_,?_⟩
  · intro a ha h
    obtain ⟨w,g⟩ := cover (⟨fun _ _ => a,fun _ _ => ha,fun _ _ _ _ _ => Nat.le_refl _⟩ :
      Arrow 0 A.len) (fun _ _ => h)
    exact ⟨_,_,congrArg Arrow.first g⟩
  · intro D f g e
    apply v.cancel
    · apply Arrow.ext
      exact fun i hi => b.mono (congrArg (fun q : Hom D A => q.outer.atV i hi) e)
    exact (Theta.assoc _ _ _).symm.trans ((congrArg (fun q => mul q p) e).trans (Theta.assoc _ _ _))
  intro D f e
  obtain ⟨w,a⟩ := cover f.outer e
  obtain ⟨g,l,h⟩ := v.cartesian (E := D) w (mul f p) (congrArg (fun s => Arrow.comp s p.outer) a)
  exact ⟨g,u.cancel ((congrArg (fun s => Arrow.comp s r.outer) l).trans a)
    ((Theta.assoc _ _ _).trans h)⟩

theorem deletion {p : Hom A S} (hp : Padded p) (e : j ≤ A.len) (d : J j)
    (t : Arrow A.len m) (k : Survives p.outer J) (l : Keeps t J i) :
    ∃ (E : Shape C) (r : Hom E A), E.len < A.len ∧ Omit r j ∧ Padded (mul r p) ∧
      Survives (mul r p).outer (traced r.outer J) ∧ Keeps (r.outer.comp t) (traced r.outer J) i := by
  obtain ⟨n,u⟩ : ∃ n, A.len = n+1 := by
    obtain ⟨a,v,_,w⟩ := l
    have h : a ≠ j := fun g => w (g.symm ▸ d)
    exact ⟨A.len-1,by omega⟩
  obtain ⟨r,b,w,z⟩ : ∃ r : Arrow n A.len,
      (Increasing r ∧ misses r j ∧ ∀ {m} (a : Arrow m A.len), misses a j → ∃ g, Arrow.comp g r = a) ∧
      Survives (r.comp p.outer) (traced r J) ∧ Keeps (r.comp t) (traced r J) i := by
    suffices ∀ {s} (f : Arrow s S.len) (q : Arrow s m), s = n+1 → j ≤ s →
        Survives f J → Keeps q J i →
        ∃ r : Arrow n s, (Increasing r ∧ misses r j ∧
          ∀ {m} (a : Arrow m s), misses a j → ∃ g, Arrow.comp g r = a) ∧
          Survives (r.comp f) (traced r J) ∧ Keeps (r.comp q) (traced r J) i from
      this _ _ u e k l
    rintro _ _ _ rfl g y x
    exact ⟨trim n j,⟨inc _ _,evades _ _,fun _ a => through g a⟩,
      fun a ha => kept g d (y a ha),kept g d x⟩
  obtain ⟨y,q,v,g⟩ := exact_padding S _ (Survives.onto w)
  let E : Shape C := ⟨n,y⟩
  obtain ⟨s,a,eq⟩ := hp.cartesian (E := E) r q g.symm
  rw [← eq] at v
  rw [← a] at b w z
  exact ⟨E,s,(show n < A.len by omega),compose_omit hp v b.1 b.2.1 b.2.2,v,w,z⟩

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
