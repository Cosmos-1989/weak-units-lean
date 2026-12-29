module
public import WeakUnits.PartialOrderExtension

@[expose] public section

/-! # Restriction to a single-generator quotient and enlargement along it -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Bounded.Monos
open WeakUnits.Rezk.Kan (Chains.Order)
variable {A B : Pre C} {p : Transform X Y} {g : Transform B Y}
namespace Partial
variable (a : Partial g p) (s : Transform T B)

def pull : Domain T where
  cells x := {
    has := fun t => ∃ v, a.graph ((s.val x).app t) v
    stable := by
      rintro m n u t ⟨v,h⟩
      rw [(s.val x).natural]
      exact ⟨_,a.vertical u h⟩ }
  pre := by
    rintro x y n f t ⟨v,h⟩
    change ∃ v, a.graph ((s.val x).app ((T.act f).app t)) v
    rw [s.natural]
    exact ⟨_,a.horizontal f h⟩

def read : Transform (a.pull s).obj X where
  val x := {
    app t := t.property.choose
    natural := by
      intro m n u t
      apply a.unique (((a.pull s).obj.obj x).act u t).property.choose_spec
      change a.graph ((s.val x).app ((T.obj x).act u t.val)) _
      rw [(s.val x).natural]
      exact a.vertical u t.property.choose_spec }
  natural := by
    intro x y n f t
    apply a.unique ((((a.pull s).obj).act f).app t).property.choose_spec
    change a.graph ((s.val x).app ((T.act f).app t.val)) _
    rw [s.natural]
    exact a.horizontal f t.property.choose_spec

theorem commute : (a.read s).thenMap p = (a.pull s).incl.thenMap (s.thenMap g) :=
  Transform.ext fun _ _ t => a.valid t.property.choose_spec

variable (v : Transform T X) (e : (a.pull s).incl.thenMap v = a.read s)
include e in
theorem agree {t : (T.obj x).obj n} {w} (h : a.graph ((s.val x).app t) w) :
    (v.val x).app t = w :=
  let r : ((a.pull s).obj.obj x).obj n := ⟨t,_,h⟩
  (apply_eq e r).trans (a.unique r.property.choose_spec h)

def enlarge (l : Mono s) (e : (a.pull s).incl.thenMap v = a.read s)
    (r : v.thenMap p = s.thenMap g) : Partial g p where
  graph {x n} t w := a.graph t w ∨
    ∃ u : (T.obj x).obj n, (s.val x).app u = t ∧ (v.val x).app u = w
  unique := by
    rintro x n t z w (b|⟨u,rfl,rfl⟩) (h|⟨k,h,rfl⟩)
    · exact a.unique b h
    · subst t
      exact (a.agree s v e b).symm
    · exact a.agree s v e h
    exact congrArg (v.val x).app (l _ _ h).symm
  vertical := by
    rintro x m n u t w (h|⟨k,rfl,rfl⟩)
    · exact .inl (a.vertical u h)
    exact .inr ⟨_,(s.val x).natural u k,(v.val x).natural u k⟩
  horizontal := by
    rintro x y n f t w (h|⟨k,rfl,rfl⟩)
    · exact .inl (a.horizontal f h)
    exact .inr ⟨_,s.natural f k,v.natural f k⟩
  valid := by
    rintro x n t w (h|⟨k,rfl,rfl⟩)
    · exact a.valid h
    exact apply_eq r k

end Partial
end Bounded.Monos
end
end WeakUnits.Theta
