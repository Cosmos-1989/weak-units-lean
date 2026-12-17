module
public import WeakUnits.PositiveKan

@[expose] public section

/-! # Adjunction, naturality and preservation of monomorphisms for positive extension -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

namespace Forms
open Runs
variable (F : Forms W)

open Pasting (Simp Map)
variable (P : Space W) {Q R : Space W} {T : Pre C}

variable {P}

noncomputable def back (a : Transform (F.lan P) T) : Mor P (restrict W T) :=
  (F.eta P).seq (arrow W a)

theorem back_extend (a : Mor P (restrict W T)) : F.back (F.extend a) = a :=
  Mor.ext fun x _ s => (F.extend_place a (C.unit x) s).trans (T.ident _)

theorem extend_back (a : Transform (F.lan P) T) : F.extend (F.back a) = a := by
  apply Transform.ext
  rintro x n ⟨y,f,h,t⟩
  exact (a.natural f (((F.eta P).val y).app t)).symm.trans
    (congrArg (a.val x).app ((F.counit P f t).trans (F.place_reduced P h t)))

theorem adjunction (a : Mor P (restrict W T)) :
    ∃ l : Transform (F.lan P) T, F.back l = a ∧
      ∀ u : Transform (F.lan P) T, F.back u = a → u = l :=
  ⟨F.extend a,F.back_extend a,fun u e => (F.extend_back u).symm.trans (congrArg F.extend e)⟩

noncomputable def map (a : Mor P Q) : Transform (F.lan P) (F.lan Q) :=
  F.extend (a.seq (F.eta Q))

theorem map_place (a : Mor P Q) (f : C.hom x y) (s : (P.obj y).obj n) :
    ((F.map a).val x).app (F.place P f s) = F.place Q f ((a.val y).app s) :=
  (F.extend_place (a.seq (F.eta Q)) f s).trans (F.counit Q f _)

theorem on_sum (a : Mor P Q) {f : C.hom x y} (h : F.reduced f) (s : (P.obj y).obj n) :
    ((F.map a).val x).app (m := n) (Entry.mk y f h s) =
      Entry.mk y f h ((a.val y).app s) := by
  have b := F.map_place a f s
  rw [F.place_reduced P h,F.place_reduced Q h] at b
  exact b

theorem map_comp (a : Mor P Q) (b : Mor Q R) :
    F.map (a.seq b) = (F.map a).thenMap (F.map b) := by
  apply Transform.ext
  rintro x n ⟨y,f,h,s⟩
  simp only [Transform.thenMap,Pasting.Map.thenMap,F.on_sum]
  rfl

theorem mono (a : Mor P Q) (h : ∀ y n, Function.Injective (@(a.val y).app n)) :
    ∀ x n, Function.Injective (@((F.map a).val x).app n) := by
  rintro x n ⟨y,f,u,t⟩ ⟨z,g,v,s⟩ e
  rw [F.on_sum,F.on_sum] at e
  obtain ⟨rfl,p,b⟩ := Entry.mk.inj e
  obtain rfl := eq_of_heq p
  obtain rfl := h _ _ (eq_of_heq b)
  rfl

end Forms
end Positive
end WeakUnits.Theta
