module
public import WeakUnits.FacePairs

@[expose] public section

/-! # A vertical contraction with centre any vertex of the horizontal simplex -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Horn
variable {i j : Nat}

variable {S : Sub (simplex n)} {u : Arrow k n} {v : Arrow m n}

theorem joint_stable (q : (joint S u).has v) {t : Arrow i n}
    (e : ∀ a ha, image u (t.atV a ha) ∨ image v (t.atV a ha)) : (joint S u).has t := by
  obtain ⟨w,h,b,c⟩ := q
  refine ⟨w,h,b,Arrow.ext (fun a ha => ?_)⟩
  have fixed {l} (r : Arrow l n) (g : r.comp w = r) (s) (hs : s ≤ n) (z : image r s) :
      w.atV s hs = s := by
    obtain ⟨i,hi,rfl⟩ := z
    exact congrArg (fun f : Arrow l n => f.atV i hi) g
  exact (e a ha).elim (fixed u b _ _) (fixed v c _ _)

theorem vertical (q : S.has u) :
    Vertical.Anodyne (inside (joint S u) (full _)) := by
  apply cone_anodyne _ (u.bound 0 (Nat.zero_le _))
  · intro m v t r
    have h {a} (ha : a ≤ m) {z} (e : z = u.atV 0 (Nat.zero_le _) ∨ z = v.atV a ha) :
        image u z ∨ image v z :=
      e.imp (fun g => ⟨0,_,g.symm⟩) (fun g => ⟨a,ha,g.symm⟩)
    constructor
    · apply joint_stable r
      intro a ha
      apply h ha
      simp only [retract]
      split <;> omega
    apply joint_stable r
    intro a ha
    apply h ha
    simp only [restore]
    split <;> omega
  exact fun _ => pair q (fun _ _ => ⟨0,_,rfl⟩)

end Horn
end WeakUnits.Pasting
