module
public import WeakUnits.SpecifiedEnd
public import WeakUnits.ConeHomotopy

@[expose] public section

/-! # Strings in the slice used to rectify a coherent family -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {a b c : J.Obj} {n k m : Nat}

def String.long (p : String J n) : J.Hom p.first p.last :=
  p.hom 0 n (Nat.zero_le _) (Nat.le_refl _)

theorem String.cut (p : String J n) (u : Arrow m n) :
    J.mul (p.front u) (J.mul (p.res u).long (p.rear u)) = p.long := by
  have e := p.comp u.first u.last n (u.mono 0 m _ _ (Nat.zero_le _)) u.last_le
    (Nat.le_refl _)
  exact (congrArg (J.mul (p.front u)) e).trans
    (p.comp 0 u.first n (Nat.zero_le _) (u.bound 0 (Nat.zero_le _)) (Nat.le_refl _))

structure Incoming (b : J.Obj) where
  src : J.Obj
  arrow : J.Hom src b

namespace Incoming

def index (b : J.Obj) : Category.{0,0} where
  Obj := Incoming b
  Hom t u := {f : J.Hom t.src u.src // J.mul f u.arrow = t.arrow}
  one t := ⟨J.one _,J.left t.arrow⟩
  mul f g := ⟨J.mul f.val g.val,(J.assoc _ _ _).trans
    ((congrArg (J.mul f.val) g.property).trans f.property)⟩
  left f := Subtype.ext (J.left f.val)
  right f := Subtype.ext (J.right f.val)
  assoc f g h := Subtype.ext (J.assoc f.val g.val h.val)

def dom (b : J.Obj) : Fun (index b) J :=
  ⟨Incoming.src,fun f => f.val,fun _ => rfl,fun _ _ => rfl⟩

def post (f : J.Hom a b) : Fun (index a) (index b) where
  obj t := ⟨t.src,J.mul t.arrow f⟩
  map g := ⟨g.val,(J.assoc _ _ _).symm.trans (congrArg (fun i => J.mul i f) g.property)⟩
  one _ := rfl
  mul _ _ := rfl

theorem ext {s t : Incoming b} (h : s.src = t.src) (e : HEq s.arrow t.arrow) : s = t := by
  cases s
  cases t
  cases h
  cases e
  rfl

theorem hom_ext {s t u v : Incoming b} (h : s = u) (k : t = v)
    {f : (index b).Hom s t} {g : (index b).Hom u v} (e : HEq f.val g.val) : HEq f g := by
  subst u v
  exact heq_of_eq (Subtype.ext (eq_of_heq e))

theorem post_id (b : J.Obj) : post (J.one b) = ident (index b) := by
  have h (t : (index b).Obj) : (post (J.one b)).obj t = t :=
    ext rfl (heq_of_eq (J.right t.arrow))
  exact fun_ext h (fun x y f => hom_ext (h x) (h y)
    (f := (post (J.one b)).map f) (g := f) HEq.rfl)

theorem post_mul (f : J.Hom a b) (g : J.Hom b c) :
    seq (post f) (post g) = post (J.mul f g) := by
  have h (t : (index a).Obj) : (seq (post f) (post g)).obj t = (post (J.mul f g)).obj t :=
    ext rfl (heq_of_eq (J.assoc t.arrow f g))
  exact fun_ext h (fun x y w => hom_ext (h x) (h y)
    (f := (seq (post f) (post g)).map w) (g := (post (J.mul f g)).map w) HEq.rfl)

def last (b : J.Obj) : (index b).Obj := ⟨b,J.one _⟩

def apex (b : J.Obj) : Fun (index b) (index b) where
  obj _ := last b
  map _ := (index b).one _
  one _ := rfl
  mul _ _ := ((index b).left _).symm

def terminal (b : J.Obj) : Change (ident _) (apex b) where
  val t := ⟨t.arrow,J.right _⟩
  natural f := Subtype.ext (f.property.trans (J.right _).symm)

end Incoming
end WeakUnits.Bar
