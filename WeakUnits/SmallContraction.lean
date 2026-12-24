module
public import WeakUnits.MarkedReflection

@[expose] public section

/-! # Contraction of vertical subdivisions by reflection onto a marked cut -/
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

open Interval
variable {Q : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

namespace Division
variable {x : Tile G} {a b c : Division x}

open Focus
variable {W : Weight G} {d : Bool}

theorem thin (f g : (category x).Hom a b) : f = g := by
  cases f; cases g; rfl

def reflect (h : inside W d x) (a : Division x) :
    Bar.Reflection (J := category x) (visible (index W d x)) a := by
  let u := Classical.choice (universal h a.value)
  exact ⟨u.obj,u.shows,⟨⟨u.arrow⟩⟩,
    fun {y} p f => ⟨⟨u.factor y p (Classical.choice f.down)⟩,rfl⟩,fun {_} _ {_ _} _ => thin _ _⟩

theorem one_row (x : Tile G) : result (Profile.disk 1) (lineOf x) = x :=
  portion_one (lineOf x) Nat.zero_lt_one

def contract (h : inside W d x) : Bar.Contracts (category x) := by
  let u := Classical.choice (universal h (one_row x))
  refine Bar.Reflection.contracts (reflect h) u.obj ?_ (fun _ _ _ _ => thin _ _)
  exact fun y p => ⟨u.factor y p (Classical.choice (Refines.of_result x y.value))⟩

theorem small (D : Widths U) (h : Seamless x) (v : number D x ≤ 1) (l : 1 < area x) :
    Nonempty (Bar.Contracts (category x)) := by
  obtain ⟨_,_,p⟩ := Focus.small D h v l
  exact ⟨contract p⟩

end Division

open Native.Diagram Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)
variable {p : Alphabet.Word (FreeSource.two G)}

open Native.FreeSource

theorem area_generated : (letters₂ G).generated p ↔ area (readDisk p) = 1 :=
  (letters₂ G).generated_iff p

theorem composite (h : ¬ (letters₂ G).generated p) : 1 < area (readDisk p) := by
  have u := area_pos (readDisk p)
  have v := mt area_generated.mpr h
  omega

theorem small (D : Widths U) (h : ¬ (letters₂ G).generated p) (v : number D (readDisk p) ≤ 1) :
    Nonempty (Bar.Contracts (presentations p)) := by
  by_cases e : Seamless (readDisk p)
  · exact Picture.of_vertical_contraction e (Classical.choice (Division.small D e v (composite h)))
  apply Classical.byContradiction
  intro g
  exact e (fun _ _ q => g (Picture.contracts D q))

end Panel

end
end WeakUnits.Cells.Plane
