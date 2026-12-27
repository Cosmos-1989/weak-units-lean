module
public import WeakUnits.ChainMaximal

@[expose] public section

/-! # Maximal partial sections subject to simplexwise constraints -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

variable {B : Space.{u} n} {X : Space.{v} n}

abbrev Condition (B : Space.{u} n) (X : Space.{v} n) :=
  ∀ {p k}, B.pt p k → X.pt p k → Prop

structure Partial (P : Condition B X) where
  graph : Condition B X
  unique : ∀ {p k} {x : B.pt p k} {y z}, graph x y → graph x z → y = z
  stable : ∀ {p q k l} (a : Op p q) (s : Delta k l) {x : B.pt q l} {y},
    graph x y → graph (B.res a s x) (X.res a s y)
  valid : ∀ {p k} {x : B.pt p k} {y}, graph x y → P x y

variable {P : Condition B X}
namespace Partial
variable {a b c : Partial P}

def Le (a b : Partial P) :=
  ∀ {p k} {x : B.pt p k} {y}, a.graph x y → b.graph x y

theorem ext (e : Le a b) (h : Le b a) : a = b := by
  cases a
  cases b
  cases (show @Partial.graph _ B X P _ = @Partial.graph _ B X P _ from
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => propext ⟨e,h⟩)
  rfl

structure Ext (d : Partial P) where
  part : Partial P
  above : Le d part

variable (d : Partial P)

def order : Chains.Order (Ext d) where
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
      stable := by
        rintro p q k l a s x y (u|⟨t,h,e⟩)
        · exact .inl (d.stable a s u)
        exact .inr ⟨t,h,t.part.stable a s e⟩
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

end
end WeakUnits.Rezk.Kan
