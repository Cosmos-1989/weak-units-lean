module
public import WeakUnits.RezkHomotopyEquivalence

@[expose] public section

/-! # Small lifting tests for large multisimplicial spaces -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

/-- Both the indexing presheaf and each generating inclusion are small.
    The classifying diagrams themselves live one universe up. -/
structure Test (n : Nat) where
  space : Space.{0} n
  face : Part space

def incl {B : Space.{u} n} (A : Part B) : Hom A.obj B :=
  ⟨fun x => x.val,fun _ _ _ => rfl⟩

def all (B : Space.{u} n) : Part B where
  has _ := True
  stable _ _ _ _ := trivial

abbrev atTime (i : Fin 2) (k : Nat) : Delta k 1 := (Delta.drop k).comp (Delta.point i)

def atEnd (i : Fin 2) (X : Space.{u} n) : Hom X (cylinder X) :=
  ⟨fun x => (atTime i _,x),fun _ _ _ => rfl⟩

def forget (X : Space.{u} n) : Hom (cylinder X) X :=
  ⟨fun t => t.2,fun _ _ _ => rfl⟩

def tube {X : Space.{u} n} (A : Part X) (i : Fin 2) : Part (cylinder X) where
  has {p k} t := A.has t.2 ∨ t.1 = atTime i k
  stable := by
    rintro p q k l b s ⟨t,x⟩ h
    change A.has x ∨ t = atTime i l at h
    rcases h with h|rfl
    · exact .inl (A.stable b s h)
    exact .inr rfl

def Cylinder (t : Test n) : Prop :=
  ∃ (B : Space.{0} n) (A : Part B) (i : Fin 2), t = ⟨cylinder B,tube A i⟩

def Lift {B : Space.{u} n} (A : Part B) {X : Space.{v} n} {Y : Space.{w} n}
    (f : Hom X Y) : Prop :=
  ∀ (a : Hom A.obj X) (b : Hom B Y), a.comp f = (incl A).comp b →
    ∃ g : Hom B X, (incl A).comp g = a ∧ g.comp f = b

def Right (G : Test n → Prop) {X : Space.{v} n} {Y : Space.{w} n} (f : Hom X Y) :=
  ∀ t, G t → Lift t.face f

def FibreMap {X : Space.{v} n} {Y : Space.{w} n} (f : Hom X Y) : Prop :=
  Right Cylinder f

def terminal (n : Nat) : Space.{1} n where
  pt _ _ := PUnit
  res _ _ _ := PUnit.unit
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def endMap (X : Space.{u} n) : Hom X (terminal n) :=
  ⟨fun _ => PUnit.unit,fun _ _ _ => rfl⟩

def Fibrant (X : Space.{u} n) := FibreMap (endMap X)

theorem app_eq {X : Space.{u} n} {Y : Space.{v} n} {f g : Hom X Y}
    (e : f = g) (x : X.pt p k) : f.app x = g.app x :=
  congrArg (fun h : Hom X Y => h.app x) e

theorem FibreMap.lift {X : Space.{v} n} {Y : Space.{w} n} {f : Hom X Y}
    (h : FibreMap f) {B : Space.{0} n} (A : Part B) (i) : Lift (tube A i) f :=
  h _ ⟨B,A,i,rfl⟩

end
end WeakUnits.Rezk.Kan
