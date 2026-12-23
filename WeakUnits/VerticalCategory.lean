module
public import WeakUnits.DivisionOrder

@[expose] public section

/-! # The actual presentation category of a word without horizontal cuts -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Native.Diagram Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)
variable {p : Alphabet.Word (FreeSource.two G)}

namespace Picture

def expand (p : Alphabet.Word (FreeSource.two G)) :
    Ordinary.Fun (Division.category (readDisk p)) (category p) where
  obj := ofDivision
  map f := from_string (Classical.choice f.down)
  one _ := unique_vertical _ _
  mul _ _ := unique_vertical _ _

theorem ofDivision_injective : Function.Injective (ofDivision (p := p)) := by
  intro a b e
  exact Division.antisymm ((refinement a b).mp ⟨e ▸ (category p).one (ofDivision a)⟩)
    ((refinement b a).mp ⟨e ▸ (category p).one (ofDivision a)⟩)

variable (h : Seamless (readDisk p))

def compress (h : Seamless (readDisk p)) :
    Ordinary.Fun (category p) (Division.category (readDisk p)) where
  obj x := (all_columns h x).choose
  map := by
    intro x y f
    refine ⟨(refinement _ _).mp ?_⟩
    rw [(all_columns h x).choose_spec,(all_columns h y).choose_spec]
    exact ⟨f⟩
  one _ := rfl
  mul _ _ := rfl

theorem compress_expand : Bar.seq (compress h) (expand p) = Bar.ident (category p) := by
  apply Bar.fun_ext (fun x => (all_columns h x).choose_spec)
  intro x y f
  have aux {a b u v : Picture p} (i : a = u) (j : b = v)
      (g : (category p).Hom a b) (k : (category p).Hom u v) : HEq g k := by
    cases i; cases j
    exact heq_of_eq (thin h a b g k)
  exact aux (all_columns h x).choose_spec (all_columns h y).choose_spec _ _

theorem expand_compress : Bar.seq (expand p) (compress h) = Bar.ident (Division.category (readDisk p)) := by
  have e (x : Division (readDisk p)) :
      (compress h).obj ((expand p).obj x) = x :=
    ofDivision_injective (all_columns h (ofDivision x)).choose_spec
  apply Bar.fun_ext e
  intro x y f
  have aux {a b u v : Division (readDisk p)} (i : a = u) (j : b = v)
      (g : PLift (Division.le a b)) (k : PLift (Division.le u v)) : HEq g k := by
    cases i; cases j; exact heq_of_eq (Subsingleton.elim _ _)
  exact aux (e x) (e y) _ _

include h in
theorem of_vertical_contraction (c : Bar.Contracts (Division.category (readDisk p))) :
    Nonempty (Bar.Contracts (presentations p)) := by
  apply retract
  refine c.retract (compress h) (expand p) ?_
  rw [compress_expand]
  exact ⟨fun i => (category p).one i,fun _ => thin h _ _ _ _⟩

end Picture

end Panel

end
end WeakUnits.Cells.Plane
