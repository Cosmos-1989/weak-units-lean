module
public import WeakUnits.StripOrder

@[expose] public section

/-! # Identifying one-column presentations with vertical strings -/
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

def column (P : Profile 1) (s : Strip G P.shape) : Label G P.one :=
  ⟨_,bead (N := vertical G) s.val⟩

theorem column_of (P : Profile 1) (s : Label G P.one) :
    column P (row s (0 : Fin 1)) = s := by
  apply Band.ext Nat.zero_lt_one
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem col_product (P : Profile 1) (s : Strip G P.shape) :
    product (column P s) = result P s :=
  congrArg (readDisk (G := G)) (total_bead (N := vertical G) (by decide) P s.val)

abbrev inner (f : Pasting.Arrow P.outer.len Q.outer.len) :=
  OrdinalShape.map P.shape Q.shape f

def long (P : Profile 1) := 1 < P.outer.len

theorem long_iff (P : Profile 1) : long P ↔ P.large := by
  constructor
  · exact fun p h => (Nat.not_le_of_gt p) h.1
  exact fun k => Nat.lt_of_not_ge fun p => k ⟨p,fun _ => trivial⟩

theorem up_eq (f : (theta 1).hom P.shape Q.shape) (p : (site 1).has f) (t : Strip G Q.shape) :
    restrict (X := P.one) (Y := Q.one) (Strings.up f) (up_mem p) (column Q t) =
      column P (Band.pull (N := last G) (by decide) f p t) :=
  congrArg (Piece.mk _ (A := String.layer (vertical G) P.one.outer))
    (Native.String.up (N := vertical G) (by decide) t.val f p)

def from_string (g : Refines P Q s t) : Ref (column P s) (column Q t) where
  map := Strings.up (inner (P := P) (Q := Q) g.arrow)
  pos := up_mem (W := site 1) ⟨g.positive,fun _ _ _ => trivial⟩
  act := ⟨⟨rfl,rfl⟩,fun _ _ _ => (OrdinalShape.active_iff _).mpr g.active⟩
  eq := (up_eq _ _ t).trans (congrArg (column P) g.value)

theorem up_of (f : (theta 2).hom P.one.shape Q.one.shape)
    (p : (site 2).has f) (h : (Support.thetaSystem 2).active f) :
    ∃ g : (theta 1).hom P.shape Q.shape, (site 1).has g ∧ (Support.thetaSystem 1).active g ∧
      Strings.up g = f := by
  have c : Theta.Cross (Theta.Hom.outer f) (0 : Fin 1) (0 : Fin 1) :=
    ⟨Nat.le_of_eq h.1.1,Nat.lt_of_lt_of_eq Nat.zero_lt_one h.1.2.symm⟩
  refine ⟨_,p.2 _ _ c,h.2 _ _ c,Theta.Hom.ext (Strings.arrow_ext h.1.1.symm h.1.2.symm) ?_⟩
  intro i j a b
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem as_string (f : Ref (column P s) (column Q t)) :
    ∃ g : Refines P Q s t, from_string g = f := by
  rcases f with ⟨f,p,k,e⟩
  obtain ⟨g,q,l,rfl⟩ := up_of (P := P) (Q := Q) f p k
  have a := (up_eq (P := P) (Q := Q) g q t).symm.trans e
  have b : Band.pull (N := last G) (by decide) g q t = s :=
    congrArg (fun u : Label G P.one => row u (0 : Fin 1)) a
  exact ⟨⟨Theta.Hom.outer g,q.1,l.1,b⟩,Ref.ext (congrArg Strings.up (OrdinalShape.ext rfl))⟩

theorem unique_vertical (f g : Ref (column P s) (column Q t)) : f = g := by
  obtain ⟨a,rfl⟩ := as_string f
  obtain ⟨b,rfl⟩ := as_string g
  exact congrArg from_string (a.unique b)

end Panel

end
end WeakUnits.Cells.Plane
