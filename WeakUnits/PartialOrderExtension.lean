module
public import WeakUnits.CellPanels

@[expose] public section

/-! # A maximal partial diagonal in any presheaf lifting square -/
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
variable {a b c : Partial g p}

def Le (a b : Partial g p) :=
  ∀ {p k} {x : (B.obj p).obj k} {y}, a.graph x y → b.graph x y

theorem ext (e : Le a b) (h : Le b a) : a = b := by
  cases a
  cases b
  cases (show @Partial.graph _ _ _ _ _ _ _ = @Partial.graph _ _ _ _ _ _ _ from
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => propext ⟨e,h⟩)
  rfl

structure Ext (d : Partial g p) where
  part : Partial g p
  above : Le d part

variable (d : Partial g p)

def order : WeakUnits.Rezk.Kan.Chains.Order (Ext d) where
  le a b := Le a.part b.part
  reflexive _ := fun h => h
  trans := by intro _ _ _ x y p k t u g; exact y (x g)
  anti := by
    rintro ⟨x,h⟩ ⟨y,l⟩ a b
    obtain rfl := Partial.ext (a := x) (b := y) a b
    rfl
  join C s := {
    part := {
      graph := fun x y => d.graph x y ∨ ∃ t, C t ∧ t.part.graph x y
      unique := by
        rintro p k x y z (a|⟨a,h,e⟩) (b|⟨b,j,f⟩)
        · exact d.unique a b
        · exact b.part.unique (b.above a) f
        · exact a.part.unique e (a.above b)
        rcases s h j with t|t
        · exact b.part.unique (t e) f
        exact a.part.unique e (t f)
      vertical := by
        rintro p k l u x y (a|⟨t,h,e⟩)
        · exact .inl (d.vertical u a)
        exact .inr ⟨t,h,t.part.vertical u e⟩
      horizontal := by
        rintro p q k f x y (a|⟨t,h,e⟩)
        · exact .inl (d.horizontal f a)
        exact .inr ⟨t,h,t.part.horizontal f e⟩
      valid := by
        rintro p k x y (u|⟨t,h,e⟩)
        · exact d.valid u
        exact t.part.valid e }
    above := fun h => .inl h }
  ub := by
    intro C _ x h p k t u g
    exact .inr ⟨x,h,g⟩
  least := by
    rintro C _ x h p k t u (v|⟨y,j,e⟩)
    · exact x.above v
    exact h j e

theorem maximal : ∃ a, Le d a ∧ ∀ b, Le a b → Le b a := by
  obtain ⟨x,m⟩ := (order d).maximal
  exact ⟨x.part,x.above,fun b t => m ⟨b,fun h => t (x.above h)⟩ t⟩

end Partial
end Bounded.Monos
end
end WeakUnits.Theta
