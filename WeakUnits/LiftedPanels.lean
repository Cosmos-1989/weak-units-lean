module
public import WeakUnits.LiftedStrings

@[expose] public section

/-! # Unique lifting of the actual nontrivial presentations of a word without seams -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band
variable {G K L : U.Ends → Type}

namespace Subst
variable (f : Subst G K) {x y z : Tile G}

open Panel
variable {X : (theta 1).Obj} {P Q : Profile 1} {R : Profile 2}
    {s t : Strip G X} {l m u : Nat} {p : Alphabet.Word (two G)}

variable {f : Subst G K} {good : Tile G → Prop}
namespace Lifts
variable (H : f.Lifts good)

open Native.String
open PureSite.Term (Presentation)

theorem line_shape (r : Label G R) (h : Seamless (product r)) : ∃ P : Profile 1, R = P.one :=
  Profile.short (Nat.le_of_not_gt (fun t => h (end_pair r Nat.zero_lt_one t)))

theorem actual_read (v : Presentation p) : (Picture.read v).actual = v := by
  rcases v with ⟨(_|a),h,k,s,e⟩
  · exact (h trivial).elim
  rfl

theorem read_actual (v : Picture p) : Picture.read v.actual = v := by
  rcases v with ⟨⟨a,h,k⟩,l,⟨⟨⟩,s⟩,e⟩
  rfl

include H

theorem panel_exists (r : Label K R) (e : f.act x = product r)
    (h : Seamless (f.act x)) (v : good x) : ∃ s : Label G R, product s = x ∧ f.panel s = r := by
  obtain ⟨P,rfl⟩ := line_shape r (e ▸ h)
  let a := row r (0 : Fin 1)
  have b : column P a = r := column_of P r
  obtain ⟨s,q,t⟩ := H.strip_exists a (e.trans
    ((congrArg product b.symm).trans (col_product P a))) v
  exact ⟨column P s,(col_product _ _).trans q,(f.on_column s).trans
    ((congrArg (column P) t).trans b)⟩

theorem panel_unique {r t : Label G R} (u : product r = x) (j : product t = x)
    (h : Seamless (f.act x)) (v : good x) (e : f.panel r = f.panel t) : r = t := by
  obtain ⟨P,rfl⟩ := line_shape r (u.symm ▸ f.seamless h)
  let a := row r (0 : Fin 1)
  let b := row t (0 : Fin 1)
  have m : column P a = r := column_of P r
  have n : column P b = t := column_of P t
  have q := (col_product P a).symm.trans ((congrArg product m).trans u)
  have l := (col_product P b).symm.trans ((congrArg product n).trans j)
  have z : f.strip a = f.strip b :=
    congrArg (fun s : Label K P.one => row s (0 : Fin 1)) e
  exact m.symm.trans ((congrArg (column P) (H.strip_unique (q.trans l.symm) (q.symm ▸ v) z)).trans n)

theorem picture_unique (h : Seamless (f.act (readDisk p))) (v : good (readDisk p)) :
    Function.Injective (f.picture (p := p)) := by
  rintro ⟨R,l,r,u⟩ ⟨S,k,t,j⟩ e
  have m : R = S := congrArg Picture.shape e
  subst S
  have b : f.panel r = f.panel t := eq_of_heq (Picture.mk.inj e).2
  cases H.panel_unique u j h v b
  rfl

theorem naming (h : Seamless (f.act (readDisk p))) (v : good (readDisk p)) :
    PureSite.Term.Naming f.nerve p := by
  constructor
  · intro z
    rw [← actual_read z]
    generalize Picture.read z = y
    rcases y with ⟨R,k,t,g⟩
    obtain ⟨s,u,l⟩ := H.panel_exists (x := readDisk p) t g.symm h v
    let a : Picture p := ⟨R,k,s,u⟩
    refine ⟨a.actual,?_⟩
    rw [← f.actual]
    apply congrArg Picture.actual
    cases l
    rfl
  intro a b e
  rw [← actual_read a,← actual_read b,← f.actual,← f.actual] at e
  have q := congrArg Picture.read e
  rw [read_actual,read_actual] at q
  exact (actual_read a).symm.trans ((congrArg Picture.actual (H.picture_unique h v q)).trans (actual_read b))

end Lifts

end Subst

end
end WeakUnits.Cells.Plane
