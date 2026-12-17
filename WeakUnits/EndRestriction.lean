module
public import WeakUnits.ReadEnd

@[expose] public section

/-! # The two endpoint transports in the homotopy end adjunction -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

theorem first_multiply (T : Space V) (p : Strand V m) (u : Arrow k m) (v : Arrow l k)
    (x : (T.obj (p.res (v.comp u)).first).obj l) :
    (T.act (p.front (v.comp u)).val (p.front (v.comp u)).property).app x =
      (T.act (p.front u).val (p.front u).property).app
        ((T.act ((p.res u).front v).val ((p.res u).front v).property).app x) := by
  refine Eq.trans ?_ (T.comp _ _ _ _ _).symm
  have eq {a b} {f g : D.hom a b} (h : V.has f) (i : V.has g) (z : (T.obj b).obj l)
      (r : f = g) : (T.act f h).app z = (T.act g i).app z := by cases r; rfl
  exact eq _ _ _ (congrArg Subtype.val (p.front_mul v u).symm)

variable (f : Mor (P.tensor (simplex n)) (extend F T))

theorem shift_last (p : Strand V m) (u : Arrow k m) (v : Arrow l k)
    (x : (P.obj (F.obj p.last)).obj l) (a : Arrow l n) :
    ((f.val (F.obj p.last)).app (m := l) (x,a)).val ((principal p F).res (v.comp u)) (Arrow.ident _) =
      ((f.val (F.obj (p.res u).last)).app (m := l)
        (((P.pull F).act (p.rear u).val (p.rear u).property).app x,a)).val
          ((principal (p.res u) F).res v) (Arrow.ident _) := by
  let q := (principal (p.res u) F).res v
  let b := (f.val (F.obj p.last)).app (m := l) (x,a)
  have se := congrArg (fun z : Bar.String (Slice.cat F (F.obj p.last)) k => z.res v)
    (principal_res p F u)
  have he := congr b (Arrow.ident l) se
  have ee := eq_of_heq he
  exact ee.trans (congrArg
      (fun z : ((extend F T).obj (F.obj (p.res u).last)).obj l => z.val q (Arrow.ident l))
      (f.natural _ (F.keep (p.rear u).property) (n := l) (x,a)).symm)

def family : (derived (P.pull F) T).obj n where
  val p u _ := readMap f p u
  natural := by
    intro k m v p u h
    apply Pasting.Map.ext
    intro l z
    exact (first_multiply T p v z.2 _).trans
      (congrArg (fun t => (T.act (p.front v).val (p.front v).property).app
        ((T.act ((p.res v).front z.2).val ((p.res v).front z.2).property).app t))
          (shift_last f p v z.2 z.1 (z.2.comp (v.comp u))))

def forward (F : Index V W) (P : Space W) (T : Space V) :
    Map (P.maps (extend F T)) (derived (P.pull F) T) :=
  ⟨family,fun _ _ => rfl⟩

end Ran
end Positive
end WeakUnits.Theta
