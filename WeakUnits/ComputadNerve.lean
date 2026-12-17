module
public import WeakUnits.BasedCollapse

@[expose] public section

/-! # The nerves on the actual homs of a positive computad -/
namespace WeakUnits.Rewriting
open Interval Enriched Boundary Theta Stack
variable {P : Rules} {G : Incidence P.Edge} {Z : Three P}

namespace Incidence.Legal
variable (H : G.Legal P.sig)

include H in
theorem linear {n} (p : Chain (category₂ P) n) (k t a b) (i j) :
    G.Walk i (p.part k t a b).src j ↔ G.Walk i p.total.src j := by
  have u := p.cut k (Nat.le_trans a b)
  have v := p.join k t n a b (Nat.le_refl _)
  have e : p.total.src = (p.part 0 k (Nat.zero_le _) _).src := u.src
  have r : (p.part 0 k (Nat.zero_le _) _).dst = (p.part k t a b).src :=
    u.1.trans v.src
  rw [e,← r]
  exact (Cell.walk _ H _ _).symm

include H in
theorem column {X : Stack.Board} (p : (strict Z).Inside X) (k hk) (i j) :
    G.Walk i (p.obj k hk) j ↔ G.Walk i (p.obj 0 (Nat.zero_le _)) j := by
  let a := p.base.part 0 k (Nat.zero_le _) hk
  have s : (Cell3.src a).src = p.obj 0 (Nat.zero_le _) :=
    (p.base.source _ _ _ _).trans (p.base_vertex _ _)
  have t : (Cell3.src a).dst = p.obj k hk :=
    (p.base.target _ _ _ _).trans (p.base_vertex _ _)
  erw [← t,← s]
  exact (Cell.walk _ H _ _).symm

noncomputable def plane : Boundary (free P).plane G where
  word p := Cell.src (Chain.total (A := (free P).vertical) p)
  unit _ := rfl
  mul p q _ := (congrArg Cell.src ((free P).stack.total (p := p) (q := q) rfl)).trans
    (Cell.src_tensor _ _)
  restrict := by
    intro x y f p i j
    exact H.linear p _ _ ((Hom.outer f).mono 0 _ (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _))
      ((Hom.outer f).bound _ (Nat.le_refl _)) i j

noncomputable def space (Z : Three P) : Boundary (strict Z).outside G where
  word p := Panel.obj (A := (strict Z).inside) p 0 (Nat.zero_le _)
  unit _ := rfl
  mul _ _ _ := rfl
  restrict f p i j := H.column (Z := Z) p _ ((Hom.outer f).bound 0 (Nat.zero_le _)) i j

end Incidence.Legal

namespace Computad
open Collapse
variable (C : Computad Z)

noncomputable def nerve₂ : Site.SetPre (theta 2) := C.low.plane.nerve
noncomputable def nerve₃ : Site.SetPre (theta 3) := (C.low.space Z).nerve

theorem preserve₂ {X} {p : C.nerve₂.obj X}
    (h : Nondegenerate (Support.thetaSystem 2) C.nerve₂ p) :
    Preserves (X := C.nerve₂) (Support.thetaSystem 2) p :=
  Based.preserves (thetaClosed 1) (L := C.low.plane) (p := p)
    (fun {_ _} => plane_preserves) h

theorem preserve₃ {X} {p : C.nerve₃.obj X}
    (h : Nondegenerate (Support.thetaSystem 3) C.nerve₃ p) :
    Preserves (X := C.nerve₃) (Support.thetaSystem 3) p :=
  Based.preserves (thetaClosed 2) (L := C.low.space Z) (p := p)
    (fun {_ _} => space_preserves) h

theorem same_quotient {x y z} {a : C.nerve₃.obj z} {b : C.nerve₃.obj y}
    (h : Nondegenerate (Support.thetaSystem 3) C.nerve₃ a)
    {r : (theta 3).hom x y} (s : Split r) (k : Nondegenerate (Support.thetaSystem 3) C.nerve₃ b)
    (f : (theta 3).hom x z) (e : C.nerve₃.res f a = C.nerve₃.res r b) :
    ∃ d, (theta 3).mul r d = f ∧ C.nerve₃.res d a = b :=
  same_collapse (thetaClosed 3) (C.preserve₃ h) s k f e

end Computad
end WeakUnits.Rewriting
