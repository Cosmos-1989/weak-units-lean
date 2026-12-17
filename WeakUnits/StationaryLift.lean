module
public import WeakUnits.TerminalSlide
public import WeakUnits.SpacesOver

@[expose] public section

/-! # Lifting a homotopy along a fibration relative to any stationary subspace -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Track
variable {p : Map X Y}

theorem relative (k : KanFibration p) (s : Map K X) (g : Map (slab K) Y) (i : Fin 2)
    (e : ∀ {n} (x : K.obj n), p.app (s.app x) = g.app (x,const i n))
    (fix : ∀ {n} (x : K.obj n), U.has x → ∀ t, g.app (x,t) = p.app (s.app x)) :
    ∃ l : Map (slab K) X, (∀ {n} (x : K.obj n), l.app (x,const i n) = s.app x) ∧
      (∀ {n} (x : K.obj n), U.has x → ∀ t, l.app (x,t) = s.app x) ∧
      (∀ {n} (x : K.obj n) t, p.app (l.app (x,t)) = g.app (x,t)) := by
  let A := (line U).union (endAt (full K) i)
  let a : PartialMap A X := ⟨fun x _ => s.app x.1,fun u x _ => s.natural u x.1⟩
  let b : PartialMap (line (full K)) Y := ⟨fun x _ => g.app x,fun u x _ => g.natural u x⟩
  have inc : Below A (line (full K)) := fun _ _ => trivial
  have on : a.post p = b.restr inc := by
    apply PartialMap.ext
    rintro n ⟨x,t⟩ (h|⟨_,h⟩)
    · exact (fix x h t).symm
    change t = const i n at h
    subst t
    exact e _
  obtain ⟨l,r,m⟩ := k inc (either U (full K) i) a b on
  exact ⟨⟨fun x => l.val x trivial,fun u x => l.natural u x trivial⟩,
    fun x => val_eq r (x,const i _) (.inr ⟨trivial,rfl⟩),
    fun x h t => val_eq r (x,t) (.inl h),fun x t => val_eq m (x,t) trivial⟩

end Track
end WeakUnits.Pasting
