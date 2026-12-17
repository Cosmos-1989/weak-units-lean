module
public import WeakUnits.SimplicialCategory

@[expose] public section

/-! # The canonical cone over each labelled component -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

namespace Augment.Split
variable {D : System} {Y : Simp} {A : Augment D Y} (S : Split A)

variable {a b c d : (D.cat n).Obj}

theorem one {s : Y.obj n} (e : a = S.base s) (f g : (D.cat n).Hom a b) : f = g := by
  subst a
  obtain rfl : s = A.label b := (S.over s).symm.trans (A.same f)
  exact ((S.initial b).choose_spec f).trans ((S.initial b).choose_spec g).symm

theorem same {s : Y.obj n} (e : a = S.base s) (h : a = c) (l : b = d)
    (f : (D.cat n).Hom a b) (g : (D.cat n).Hom c d) : HEq f g := by
  subst c d
  exact heq_of_eq (S.one e f g)

def root (n : Nat) : Fun (D.cat n) (D.cat n) where
  obj i := S.base (A.label i)
  map := by
    intro a b f
    rw [A.same f]
    exact (D.cat n).one _
  one _ := S.one rfl _ _
  mul _ _ := S.one rfl _ _

noncomputable def cone (n : Nat) : Change (S.root n) (ident (D.cat n)) where
  val i := (S.initial i).choose
  natural _ := S.one rfl _ _

def includeBase : Map Y D.diag where
  app y := String.const (S.base y) _
  natural u y := (congrArg (fun a => String.const a _) (S.natural u y)).trans
    (String.post_const _ _ _).symm

theorem right (y : Y.obj n) : A.project.app (S.includeBase.app y) = y := S.over y

theorem constant (p : String (D.cat n) n) :
    p.post (S.root n) = S.includeBase.app (A.project.app p) := by
  have h (i hi) : (p.post (S.root n)).obj i hi = S.base (A.project.app p) :=
    congrArg S.base (A.value p i hi)
  exact String.ext h (fun _ _ _ _ => S.same rfl (h _ _) (h _ _) _ _)

end Augment.Split
end WeakUnits.Bar
