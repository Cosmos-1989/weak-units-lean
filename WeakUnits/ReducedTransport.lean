module
public import WeakUnits.PositiveAdjunction
public import WeakUnits.WideFunctors

@[expose] public section

/-! # A criterion for interchanging restriction and free extension by degeneracies -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Index
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}


variable (F : Index V W) (U : Forms V) (G : Forms W)

/-- A bijection of reduced arrows out of each source object, allowing
their target to vary. -/
structure ExactForms : Prop where
  image : ∀ {s t} {f : D.hom s t}, U.reduced f → G.reduced (F.map f)
  lift : ∀ (s) {x} (f : C.hom (F.obj s) x), G.reduced f →
    ∃ t, ∃ u : D.hom s t, U.reduced u ∧ F.obj t = x ∧ HEq (F.map u) f
  one : ∀ {s t r} {u : D.hom s t} {v : D.hom s r},
    U.reduced u → U.reduced v → F.obj t = F.obj r → HEq (F.map u) (F.map v) →
      t = r ∧ HEq u v

noncomputable section
def distribute (P : Space W) : Transform (U.lan (P.pull F)) ((G.lan P).pull F.toFun) :=
  U.extend ((G.eta P).pull F)

variable {F U G}

theorem distribute_eta (P : Space W) :
    U.back (distribute F U G P) = (G.eta P).pull F :=
  U.back_extend _

theorem exact_entry (h : ExactForms F U G) (P : Space W) {s t} (f : D.hom s t)
    (r : U.reduced f) (z : (P.obj (F.obj t)).obj n) :
    ((distribute F U G P).val s).app (m := n) (Forms.Entry.mk _ f r z) =
      Forms.Entry.mk _ (F.map f) (h.image r) z :=
  (G.counit P (F.map f) z).trans (G.place_reduced P (h.image r) z)

theorem ExactForms.bijective (h : ExactForms F U G) (P : Space W) (s) (n : Nat) :
    Function.Injective (@((distribute F U G P).val s).app n) ∧
    Function.Surjective (@((distribute F U G P).val s).app n) := by
  constructor
  · rintro ⟨t,u,l,a⟩ ⟨r,v,k,b⟩ e
    have e := (exact_entry h P u l a).symm.trans (e.trans (exact_entry h P v k b))
    obtain ⟨w,x,y⟩ := Forms.Entry.mk.inj e
    obtain ⟨rfl,o⟩ := h.one l k w x
    obtain rfl := eq_of_heq o
    obtain rfl := eq_of_heq y
    rfl
  rintro ⟨x,f,k,a⟩
  obtain ⟨t,u,l,rfl,e⟩ := h.lift s f k
  obtain rfl := eq_of_heq e
  exact ⟨Forms.Entry.mk _ u l a,exact_entry h P u l a⟩

end

end Index
end Positive
end WeakUnits.Theta
