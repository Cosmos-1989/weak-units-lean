module
public import WeakUnits.InitialCones

@[expose] public section

/-! # A natural family of initial vertices contracts the diagonal over its augmentation -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

namespace Augment.Split
variable {D : System} {Y : Simp} {A : Augment D Y} (S : Split A)

theorem node (u : Arrow m n) (a : (D.cat n).Obj) (i : Nat) :
    Change.node (S.root m) (ident _) ((D.act u).obj a) i =
      (D.act u).obj (Change.node (S.root n) (ident _) a i) := by
  cases i
  · exact (congrArg S.base (A.natural u a)).trans (S.natural u _)
  rfl

theorem edge (u : Arrow m n) {a b : (D.cat n).Obj} (f : (D.cat n).Hom a b)
    (i j : Nat) (h : i ≤ j) :
    HEq ((S.cone m).edge ((D.act u).map f) i j h)
      ((D.act u).map ((S.cone n).edge f i j h)) := by
  cases i with
  | zero => exact S.same rfl (S.node u a 0) (S.node u b j) _ _
  | succ i => cases j with
    | zero => contradiction
    | succ j => exact HEq.rfl

theorem natural_switch (u : Arrow m n) (p : String (D.cat n) n) (t : Arrow n 1) :
    (S.cone m).switch (D.diag.act u p) (u.comp t) =
      D.diag.act u ((S.cone n).switch p t) :=
  String.ext (fun i hi => S.node u (p.obj _ (u.bound i hi)) _)
    (fun _ _ _ _ => S.edge u (p.hom _ _ _ _) _ _ _)

theorem over_switch (p : String (D.cat n) n) (t : Arrow n 1) :
    A.project.app ((S.cone n).switch p t) = A.project.app p := by
  have eq (a : (D.cat n).Obj) (j : Nat) :
      A.label (Change.node (S.root n) (ident _) a j) = A.label a := by
    cases j
    · exact S.over _
    rfl
  exact eq _ _

theorem fixed_switch (y : Y.obj n) (t : Arrow n 1) :
    (S.cone n).switch (S.includeBase.app y) t = S.includeBase.app y := by
  have obj (j : Nat) : Change.node (S.root n) (ident _) (S.base y) j = S.base y := by
    cases j
    · exact congrArg S.base (S.over y)
    rfl
  exact String.ext (fun _ _ => obj _) (fun _ _ _ _ => S.same (obj _) (obj _) (obj _) _ _)

noncomputable def contraction : Contraction A.project where
  sectionMap := S.includeBase
  right := S.right
  run p t := (S.cone _).switch p t
  natural := S.natural_switch
  start p := ((S.cone _).start _).trans (S.constant p)
  finish _ := rfl
  over := S.over_switch
  fixed := S.fixed_switch

end Augment.Split
end WeakUnits.Bar
