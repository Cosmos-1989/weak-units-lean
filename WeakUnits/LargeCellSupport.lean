module
public import WeakUnits.LargeCellLift

@[expose] public section

/-! # Small support of maps into the relative fibrant replacement -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X Y Z T : Space.{1} n}
variable {G : Test n → Prop} {f : Hom X Y}

/-- A small family of simplices, with no restriction on their dimensions. -/
structure Family (X : Space.{1} n) where
  I : Type
  shape : I → Shape n
  degree : I → Nat
  val : ∀ i, X.pt (shape i) (degree i)

namespace Family

def In (d : Family X) (S : Part X) : Prop := ∀ i, S.has (d.val i)

def single (x : X.pt p k) : Family X :=
  ⟨Unit,fun _ => p,fun _ => k,fun _ => x⟩

def join {I : Type} (d : I → Family X) : Family X where
  I := Σ i, (d i).I
  shape j := (d j.1).shape j.2
  degree j := (d j.1).degree j.2
  val j := (d j.1).val j.2

theorem part {I : Type} {d : I → Family X} {S : Part X} (e : (join d).In S) (i) :
    (d i).In S := fun j => e ⟨i,j⟩

end Family

namespace Tree

theorem support (t : Tree G f p k) (h : Good (all X) t) :
    ∃ d : Family X, ∀ S : Part X, d.In S → Good S t := by
  induction h with
  | seed x => exact ⟨Family.single x,fun _ v => .seed _ (v ())⟩
  | @node p k i a _ e t j ih =>
    let I := Σ q, Σ l, i.face.obj.pt q l
    let d (x : I) := (ih x.2.2).choose
    refine ⟨Family.join d,fun S v => .node ?_ e t j⟩
    intro q l u
    exact (ih u).choose_spec S (Family.part v ⟨q,l,u⟩)

/-- The index of each node is small even for the class of all small
    boxes. Hence a single restriction of the original input suffices
    simultaneously for every simplex of a small parameter. -/
theorem factor {B : Space.{0} n} (u : Hom B (free G f)) :
    ∃ d : Family X, ∀ S : Part X, d.In S →
      ∃ v : Hom B (stage G f S), v.comp (includeAll G f S) = u := by
  let I := Σ p, Σ k, B.pt p k
  let d (j : I) := (support _ (u.app j.2.2).property).choose
  refine ⟨Family.join d,?_⟩
  intro S v
  have good {p k} (x : B.pt p k) : Good S (u.app x).val :=
    (support _ (u.app x).property).choose_spec S (Family.part v ⟨p,k,x⟩)
  exact ⟨⟨fun x => ⟨_,good x⟩,fun b s x => Subtype.ext (congrArg (fun t : (free G f).pt _ _ => t.val) (u.nat b s x))⟩,rfl⟩

end Tree

end
end WeakUnits.Rezk.Kan
