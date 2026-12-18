module
public import WeakUnits.OrdinalRetraction
public import WeakUnits.HornDeformation

@[expose] public section

/-! # The vertical sections of a union of diagonal faces -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Horn
variable {i j : Nat}

variable {A₀ : Sub (simplex n)} {u : Arrow k n} {v : Arrow m n}

/-- A simplicial subset of a simplex is closed under inclusion of images. -/
theorem subset_image (h : A₀.has u) (e : ∀ a ha, image u (v.atV a ha)) : A₀.has v := by
  let r (a) (ha) := (e a ha).choose
  have w (a) (ha) : r a ha ≤ k := (e a ha).choose_spec.choose
  have j (a) (ha) : u.atV (r a ha) (w a ha) = v.atV a ha := (e a ha).choose_spec.choose_spec
  have c (a b) (ha : a ≤ m) (hb : b ≤ m) (z : a ≤ b) : r a ha ≤ r b hb := by
    by_cases g : v.atV a ha = v.atV b hb
    · have d : ∀ (i l : Nat) (p : image u i) (q : image u l), i = l → p.choose ≤ q.choose :=
        fun _ _ _ _ eq => by subst_vars; exact Nat.le_refl _
      exact d _ _ (e a ha) (e b hb) g
    apply Classical.byContradiction
    intro h'
    have b' := u.mono _ _ (w b hb) (w a ha) (by omega)
    rw [j,j] at b'
    exact g (Nat.le_antisymm (v.mono a b ha hb z) b')
  have b : (⟨r,w,c⟩ : Arrow m k).comp u = v := Arrow.ext j
  exact b ▸ (show A₀.has ((⟨r,w,c⟩ : Arrow m k).comp u) from A₀.stable _ h)

def joint (A₀ : Sub (simplex n)) (u : Arrow k n) : Sub (simplex n) where
  has v := ∃ w : Arrow n n, A₀.has w ∧ u.comp w = u ∧ v.comp w = v
  stable r _ h := by
    obtain ⟨w,p,a,b⟩ := h
    exact ⟨w,p,a,congrArg (Arrow.comp r) b⟩

theorem pair (h : A₀.has u) (e : ∀ a ha, image u (v.atV a ha)) :
    (joint A₀ u).has v := by
  obtain ⟨r,p,a,b⟩ := factors u v
  refine ⟨r,subset_image h (fun l hl => (p l hl).elim id ?_),a,b⟩
  rintro ⟨i,hi,eq⟩
  exact eq ▸ e i hi

theorem pair_self (h : A₀.has u) : (joint A₀ u).has u :=
  pair h fun a ha => ⟨a,ha,rfl⟩

theorem pair_mono (r : Arrow i k) (h : (joint A₀ u).has v) :
    (joint A₀ (r.comp u)).has v := by
  obtain ⟨w,p,a,b⟩ := h
  exact ⟨w,p,congrArg (Arrow.comp r) a,b⟩

end Horn
end WeakUnits.Pasting
