module
public import WeakUnits.BlockEmbedding
public import WeakUnits.ExtraShapes
public import WeakUnits.CofinalComparison

@[expose] public section

/-! # Padded theta shapes realizing all block lengths -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

open Repetition (Term CatAt shape arrow leg top)
variable {S : Shape C} {a b : Term S} {x y z : Vtx S.len → Nat}

def cell (S : Shape C) (x : Vtx S.len → Nat) : Shape C :=
  ⟨length x,(exact_padding S (collapse x) (onto x)).choose⟩

theorem projects (S : Shape C) (x : Vtx S.len → Nat) :
    ∃ f : Hom (cell S x) S, Padded f ∧ f.outer = collapse x :=
  (exact_padding S (collapse x) (onto x)).choose_spec

def project (S : Shape C) (x : Vtx S.len → Nat) := (projects S x).choose

theorem padded (S : Shape C) (x : Vtx S.len → Nat) : Padded (project S x) :=
  (projects S x).choose_spec.1

theorem outer_project (S : Shape C) (x : Vtx S.len → Nat) : (project S x).outer = collapse x :=
  (projects S x).choose_spec.2

def entry (S : Shape C) (x : Vtx S.len → Nat) : Term S := ⟨cell S x,project S x,trivial⟩

theorem lifts (a : Term S) (u : Arrow (shape a).len (length x)) (h : Increasing u)
    (w : u.comp (collapse x) = a.arrow.outer) :
    ∃ f : a.To (entry S x), (leg f).outer = u := by
  obtain ⟨v,r,t⟩ := (padded S x).cartesian u a.arrow
    ((congrArg (Arrow.comp u) (outer_project S x)).trans w)
  exact ⟨⟨v,⟨r.symm ▸ h,fun _ _ _ => trivial⟩,t⟩,r⟩

theorem ext {f g : a.To (entry S x)} (e : (leg f).outer = (leg g).outer) : f = g :=
  Slice.To.ext ((padded S x).cancel e (f.comm.trans g.comm.symm))

theorem lifting (S : Shape C) {x y : Vtx S.len → Nat} (f : arrows x y) :
    ∃ g : (entry S x).To (entry S y), (leg g).outer = total f :=
  lifts _ _ (total_inc f) ((over f).trans (outer_project S x).symm)

def grow (S : Shape C) {x y : Vtx S.len → Nat} (f : arrows x y) := (lifting S f).choose

theorem outer_grow (S : Shape C) {x y : Vtx S.len → Nat} (f : arrows x y) :
    (leg (grow S f)).outer = total f := (lifting S f).choose_spec

def includeBlocks (S : Shape C) : Ordinary.Fun (cat (Vtx S.len)) (CatAt S) where
  obj := entry S
  map := grow S
  one x := ext ((outer_grow S _).trans (total_one x))
  mul f g := ext ((outer_grow S _).trans ((total_mul f g).trans
    (congr (congrArg Arrow.comp (outer_grow S f).symm) (outer_grow S g).symm)))

end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
