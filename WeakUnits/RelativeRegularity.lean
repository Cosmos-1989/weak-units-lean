module
public import WeakUnits.HomSegal
public import WeakUnits.CompleteTransfer

@[expose] public section

/-! # Segal lifting over an arbitrary base with fibrant projections -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Boundary
open Pasting (PartialMap)
variable {Z : Simp} {A : Boundary (restrict W X) Z} {S : Support C}

theorem of_projections (h : SegalFibrant S X) (c : ConstantOn S)
    (e : ∀ {x y n} (f : C.hom x y) (t : (X.obj y).obj n),
      (A.proj x).app ((X.act f).app t) = (A.proj y).app t)
    (k : ∀ x, KanFibration (A.proj x)) : Good A S := by
  refine ⟨e,?_⟩
  intro x B s K U V i d a p b l r w
  by_cases g : ∃ y, ∃ f : C.hom y x, B.has f
  · obtain ⟨y,f,j⟩ := g
    let u : PartialMap V (Pasting.discrete Unit) := ⟨fun _ _ => (),fun _ _ _ => rfl⟩
    obtain ⟨t,t₁,_,t₂⟩ := (good h W).fill B s i d a p u (PartialMap.ext fun _ _ => rfl)
      (fun _ _ => PartialMap.ext fun _ _ => rfl) w
    refine ⟨t,t₁,?_,t₂⟩
    have a₁ : t.post (X.act f) = p.val f j := Label.at_eq t₂ f j
    exact (PartialMap.ext fun z h => (e f (t.val z h)).symm).trans
      ((congrArg (fun s => PartialMap.post s (A.proj y)) a₁).trans (r _ _))
  · obtain ⟨y,f,j⟩ := core_point c x
    obtain ⟨t,t₁,t₂⟩ := k x i (d.resolve_right fun l => g ⟨y,f,l _ j⟩) a b l
    exact ⟨t,t₁,t₂,Label.ext fun v u => (g ⟨_,v,u⟩).elim⟩

end Boundary

end Positive
end WeakUnits.Theta
