module
public import WeakUnits.VerticalPanels

@[expose] public section

/-! # In the absence of a seam all nontrivial presentations are vertical -/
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

open Interval
variable {Q : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

def Seamless (x : Tile G) := ∀ ⦃a b⦄, H a b x → False

structure Division (x : Tile G) where
  shape : Profile 1
  size : long shape
  labels : Strip G shape.shape
  value : result shape labels = x

namespace Picture
variable {a b : Division (readDisk p)}

def ofDivision (a : Division (readDisk p)) : Picture p :=
  ⟨_,Profile.single ((long_iff _).mp a.size),column _ a.labels,(col_product _ _).trans a.value⟩

theorem all_columns (h : Seamless (readDisk p)) (x : Picture p) :
    ∃ a : Division (readDisk p), ofDivision (p := p) a = x := by
  rcases x with ⟨X,k,s,e⟩
  have l : X.outer.len ≤ 1 := by
    apply Nat.le_of_not_gt
    intro t
    exact h (e ▸ end_pair s Nat.zero_lt_one t)
  obtain ⟨P,rfl⟩ := Profile.short l
  let a := row s (0 : Fin 1)
  have b : column P a = s := column_of P s
  have v : result P a = readDisk p := (col_product P a).symm.trans
    ((congrArg product b).trans e)
  refine ⟨⟨P,(long_iff P).mpr (Profile.unone k),a,v⟩,?_⟩
  have aux {m n : Label G P.one} (r : product m = readDisk p) (q : product n = readDisk p)
      (g : m = n) : (⟨_,k,m,r⟩ : Picture p) = ⟨_,k,n,q⟩ := by cases g; rfl
  exact aux _ e b

theorem refinement (a b : Division (readDisk p)) :
    Nonempty ((category p).Hom (ofDivision a) (ofDivision b)) ↔
      Nonempty (Refines a.shape b.shape a.labels b.labels) :=
  ⟨fun ⟨f⟩ => ⟨(as_string f).choose⟩,fun ⟨u⟩ => ⟨from_string u⟩⟩

theorem thin (h : Seamless (readDisk p)) (x y : Picture p)
    (f g : (category p).Hom x y) : f = g := by
  obtain ⟨_,rfl⟩ := all_columns h x
  obtain ⟨_,rfl⟩ := all_columns h y
  exact unique_vertical f g

end Picture

end Panel

end
end WeakUnits.Cells.Plane
