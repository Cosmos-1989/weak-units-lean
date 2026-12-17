module
public import WeakUnits.FiniteFibreProduct
public import WeakUnits.LimitLifting
public import WeakUnits.ReflectiveLimit

@[expose] public section

/-! # Homotopy limits over a prescribed constant family of boundaries -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

structure Base (P : Diagram J) (Z : Simp) where
  proj : ∀ a, Map (P.obj a) Z
  fixed : ∀ {a b n} (f : J.Hom a b) (x : (P.obj b).obj n),
    (proj a).app ((P.res f).app x) = (proj b).app x

namespace Base
variable (A : Base P Z)

def atObj (a : J.Obj) : Over Z := ⟨P.obj a,A.proj a⟩

def reindex (F : Fun K J) : Base (P.reindex F) Z :=
  ⟨fun a => A.proj (F.obj a),fun f x => A.fixed (F.map f) x⟩

structure Section (n : Nat) where
  value : Z.obj n
  cone : Cone P (simplex n)
  constant : ∀ {m} (p : String J m) (t : Arrow m n),
    (A.proj p.first).app (cone.val p t) = Z.act t value

theorem Section.ext {A : Base P Z} {s t : A.Section n} (h : s.value = t.value)
    (e : s.cone = t.cone) : s = t := by
  cases s
  cases t
  cases h
  cases e
  rfl

def limit : Over Z where
  space :=
    { obj := A.Section
      act := fun u t => ⟨Z.act u t.value,t.cone.pre (simplexMap u),
        fun p v => (t.constant p (v.comp u)).trans (Z.comp v u t.value).symm⟩
      ident := fun t => Section.ext (Z.ident t.value) rfl
      comp := fun u v t => Section.ext (Z.comp u v t.value) rfl }
  proj := ⟨fun t => t.value,fun _ _ => rfl⟩

def underlying : Map A.limit.space P.limit :=
  ⟨fun t => t.cone,fun _ _ => rfl⟩

def restrict (F : Fun K J) : Over.Hom A.limit (A.reindex F).limit where
  map :=
    { app := fun t => ⟨t.value,t.cone.restrict F,fun p u => t.constant (p.post F) u⟩
      natural := fun _ _ => rfl }
  base _ := rfl

def change {F G : Fun K J} (s : Change F G) : Over.Hom A.limit (A.reindex F).limit where
  map :=
    { app := fun t => ⟨t.value,(s.endMap P).app t.cone,fun p u =>
        (A.fixed (s.val p.first) _).trans (t.constant (p.post G) u)⟩
      natural := fun _ _ => rfl }
  base _ := rfl

def homotopy {F G : Fun K J} (s : Change F G) : Over.Path (A.restrict F) (A.change s) where
  run t v := ⟨t.value,s.across P t.cone v,fun p u =>
    (A.fixed (s.leg p.first (u.comp v).first) _).trans (t.constant (s.switch p (u.comp v)) u)⟩
  natural _ _ _ := rfl
  start t := Section.ext rfl ((s.homotopy P).start t.cone)
  finish t := Section.ext rfl ((s.homotopy P).finish t.cone)
  fixed _ _ := rfl

end Base
end Diagram
end WeakUnits.Bar
