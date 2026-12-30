module
public import WeakUnits.JoinHomotopyType

@[expose] public section

/-! # The punctured total category without auxiliary objects -/
namespace WeakUnits.Join.Diagram
open CutMaps
open Pasting (Simp HEquiv KanTest TrivialFibration)
variable {A B : Thin} (D : Diagram A B)

/-- Keep the exceptional fibre A and all objects in the ordinary fibres. -/
abbrev Object := A.Obj ⊕ (Σ b : B.Obj, (D.F b).Obj)

def relation : D.Object → D.Object → Prop
  | .inl x, .inl y => A.le x y
  | .inl x, .inr ⟨b,y⟩ => (D.F b).le ((D.atBase b).app x) y
  | .inr ⟨a,x⟩, .inr ⟨b,y⟩ => ∃ h : B.le a b, (D.F b).le ((D.up h).app x) y
  | .inr _, .inl _ => False

theorem relation_refl (x) : D.relation x x := by
  rcases x with x | ⟨b,x⟩
  · exact A.refl _
  exact ⟨B.refl _,by rw [D.unit]; exact (D.F b).refl _⟩

theorem relation_trans {x y z} (u : D.relation x y) (v : D.relation y z) : D.relation x z := by
  rcases x with x | ⟨a,x⟩ <;> rcases y with y | ⟨b,y⟩ <;> rcases z with z | ⟨c,z⟩ <;>
    simp only [relation] at u v ⊢ <;> try contradiction
  · exact A.trans u v
  · exact Thin.trans _ (Map.mono _ u) v
  · obtain ⟨e,l⟩ := v
    have p := (D.up e).mono u
    rw [D.comp] at p
    exact Thin.trans _ p l
  obtain ⟨e,l⟩ := u
  obtain ⟨f,r⟩ := v
  have p := (D.up f).mono l
  rw [D.mul] at p
  exact ⟨B.trans e f,Thin.trans _ p r⟩

def total : Thin := ⟨D.Object,D.relation,D.relation_refl,D.relation_trans⟩

def forget : Map D.total (sum A B) where
  app
    | .inl x => .inl x
    | .inr ⟨b,_⟩ => .inr b
  mono := by
    intro x y h
    rcases x with x | ⟨a,x⟩ <;> rcases y with y | ⟨b,y⟩
    · exact h
    · exact True.intro
    · exact False.elim h
    exact Exists.choose h

end WeakUnits.Join.Diagram
