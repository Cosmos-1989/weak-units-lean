module
public import WeakUnits.ThetaCollapseDrop

@[expose] public section

/-!
# Globes and principal arrows in Θ

Suspending the top globe of Θₙ produces a globe in Θₙ₊₁ from which every
shape is reached actively. A map with globular source has at most one
active choice, since the endpoints determine the outer ordinal map and
each inner component again has globular source. Split quotients preserve
globes because a section prevents any column from hitting two target
columns.
-/
namespace WeakUnits.Theta.Collapse
open WeakUnits.Pasting
variable {C : Cat} {S : Support C}

/-- One source for all principal arrows of a fixed dimension. -/
structure TopGlobe (S : Support C) where
  obj : C.Obj
  globe : S.globe obj
  arrow : ∀ y, C.hom obj y
  active : ∀ y, S.active (arrow y)

namespace TopGlobe

def endpoints (n : Nat) : Arrow 1 n where
  atV i _ := if i = 0 then 0 else n
  bound i _ := by split <;> omega
  mono i j _ _ le := by split <;> split <;> omega

noncomputable def suspend (G : TopGlobe S) : TopGlobe (Support.wreathSystem S) where
  obj := ⟨1,fun _ => G.obj⟩
  globe := ⟨Nat.le_refl 1,fun _ => G.globe⟩
  arrow y := ⟨endpoints (Shape.len y),fun _ j _ => G.arrow (Shape.slot y j)⟩
  active y := ⟨⟨rfl,rfl⟩,fun _ j _ => G.active (Shape.slot y j)⟩

end TopGlobe

noncomputable def topGlobe : (n : Nat) → TopGlobe (Support.thetaSystem n)
  | 0 => ⟨(),trivial,fun _ => (),fun _ => trivial⟩
  | n+1 => (topGlobe n).suspend

theorem thetaTop (n : Nat) :
    ∃ g : (theta n).Obj, (Support.thetaSystem n).globe g ∧
      ∀ y, ∃ f : (theta n).hom g y, (Support.thetaSystem n).active f :=
  ⟨(topGlobe n).obj,(topGlobe n).globe,fun y => ⟨_,(topGlobe n).active y⟩⟩

namespace Wreath
open Support.Wreath
variable {X Y : Shape C}

theorem active_eq {f g : Hom X Y}
    (lower : ∀ {x y} {p q : C.hom x y}, S.globe x → S.active p → S.active q → p = q)
    (hx : Globe S X) (hf : Active S f) (hg : Active S g) : f = g := by
  apply Hom.ext
  · apply Arrow.ext
    intro i hi
    have bound := hx.1
    have cases : i = 0 ∨ i = X.len := by omega
    rcases cases with rfl|rfl
    · exact hf.1.1.trans hg.1.1.symm
    · exact hf.1.2.trans hg.1.2.symm
  exact fun i j a b => lower (hx.2 i) (hf.2 i j a) (hg.2 i j b)

theorem split_globe {p : Hom X Y}
    (lower : ∀ {x y} {q : C.hom x y}, Split q → S.globe x → S.globe y)
    (hp : Split (C := wreath C) p) (hx : Globe S X) : Globe S Y := by
  obtain ⟨s,e⟩ := hp
  constructor
  · have single (j k : Fin Y.len) : j = k := by
      obtain ⟨i,_,hi⟩ := back (asSec e) j
      obtain ⟨l,_,hl⟩ := back (asSec e) k
      have one := hx.1
      have same : i = l := Fin.ext (by omega)
      subst l
      exact unique_hit (asSec e) hi hl
    apply Nat.le_of_not_gt
    intro h
    have t : (0 : Nat) = 1 :=
      congrArg Fin.val (single ⟨0,by omega⟩ ⟨1,by omega⟩)
    exact Nat.zero_ne_one t
  · intro j
    obtain ⟨i,_,hit⟩ := back (asSec e) j
    exact lower (q := p.inner i j hit) ⟨_,sec_inner e hit⟩ (hx.2 i)

end Wreath

theorem thetaGlobeActiveEq (n : Nat) {x y} {f g : (theta n).hom x y}
    (hx : (Support.thetaSystem n).globe x)
    (hf : (Support.thetaSystem n).active f) (hg : (Support.thetaSystem n).active g) : f = g := by
  induction n with
  | zero => rfl
  | succ _ ih => exact Wreath.active_eq ih hx hf hg

theorem thetaSplitGlobe (n : Nat) {x y} {p : (theta n).hom x y}
    (hp : Split p) (hx : (Support.thetaSystem n).globe x) :
    (Support.thetaSystem n).globe y := by
  induction n with
  | zero => trivial
  | succ _ ih => exact Wreath.split_globe ih hp hx

/-- The inert part of a split epimorphism has an inert section, hence
is an identity by size rigidity. -/
theorem active_of_split (S : Support C) {x y} {p : C.hom x y} (hp : Split p) :
    S.active p := by
  obtain ⟨s,e⟩ := hp
  obtain ⟨z,a,b,ha,hb,rfl⟩ := S.factor p
  rw [← C.assoc] at e
  have t : S.inert (C.mul s a) := S.inert_cancel hb (e.symm ▸ S.inert_id y)
  obtain ⟨rfl,h⟩ := S.rigid hb (Nat.le_antisymm (S.le hb) (S.le t))
  rw [eq_of_heq h,C.right]
  exact ha

/-- The principal arrows out of the top globe commute with active maps. -/
theorem top_comp (n : Nat) {x y} {p : (theta n).hom x y}
    (hp : (Support.thetaSystem n).active p) :
    (theta n).mul ((topGlobe n).arrow x) p = (topGlobe n).arrow y :=
  thetaGlobeActiveEq n (topGlobe n).globe
    ((Support.thetaSystem n).active_mul ((topGlobe n).active x) hp) ((topGlobe n).active y)

end WeakUnits.Theta.Collapse
