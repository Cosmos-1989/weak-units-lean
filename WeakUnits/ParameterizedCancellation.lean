module
public import WeakUnits.ConstantTranslations

@[expose] public section

/-! # Two-sided cancellation for families in a Segal wreath space -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

namespace Param
open Unital.Repetition (ground)
variable {a b c d : (ob X).obj 0} {R : Shape C}

variable {f f' : Map K (Room X x a b)} {g g' : Map K (Room X x b c)} {r r' : Map K (Room X x a c)}

theorem assoc (k : (ground X).Good S.wreathSystem) {j : Map K (Room X x c d)}
    {t : Map K (Room X x b d)} {p q : Map K (Room X x a d)}
    (h : Form f g r) (l : Form g j t) (u : Form r j p) (v : Form f t q) :
    Homotopic p q := by
  obtain ⟨_,_,_,m,n,w,z⟩ := tetra k f g j
  exact (compose k u w (compose k h m (.refl _) (.refl _)) (.refl _)).trans
    (compose k z v (.refl _) (compose k n l (.refl _) (.refl _)))

theorem product_unit (k : (ground X).Good S.wreathSystem) {u : Vertex X a b}
    {v : Vertex X b a} (p : Cancels (ground X) u.val v.val) (x : C.Obj) (K : Simp) :
    ∃ r, Form (fixed x u K) (fixed x v K) (fixed x r K) ∧
      Homotopic (fixed x r K) (fixed x (unit a) K) := by
  obtain ⟨j,t,z⟩ := p
  rw [vertex_src u] at z
  have l := same_ends z
  let r : Vertex X a a := ⟨j,l.1.trans (unit a).property.1,l.2.trans (unit a).property.2⟩
  exact ⟨r,fixed_triangle (u := u) (v := v) (p := r) t x K,
    fixed_same (k.endpoints C.pt) z _ _⟩

theorem cancel_left (k : (ground X).Good S.wreathSystem)
    {u : Vertex X a b} {v : Vertex X b a} (p : Cancels (ground X) u.val v.val)
    {s : Map K (Room X x b c)}
    (w : Form (fixed x v K) r s) (z : Form (fixed x u K) s r') :
    Homotopic r' r := by
  obtain ⟨t,m,h⟩ := product_unit k p x K
  obtain ⟨_,g⟩ := exists_form k (fixed x t K) r
  exact (assoc k m w g z).symm.trans (compose k g (unit_left r) h (.refl _))

theorem cancel_right (k : (ground X).Good S.wreathSystem)
    {u : Vertex X b c} {v : Vertex X c b} (p : Cancels (ground X) u.val v.val)
    (w : Form f (fixed x u K) r) (z : Form r (fixed x v K) f') :
    Homotopic f' f := by
  obtain ⟨t,m,h⟩ := product_unit k p x K
  obtain ⟨_,g⟩ := exists_form k f (fixed x t K)
  exact (assoc k w m z g).trans (compose k g (unit_right f) (.refl _) h)

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
