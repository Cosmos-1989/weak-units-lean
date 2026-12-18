module
public import WeakUnits.OrdinalProduct
public import WeakUnits.EndRestrictionLaws
public import WeakUnits.EndImage

@[expose] public section

/-! # Restriction and precomposition on rows of a rectangular diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
open Rect
open Bar (Bifunctor)
open Pasting (SimpIso)
variable {A B G H : Space (inj W)} {Y T : Space (inj V)}

def expand (F : Index V W) : Index (inj V) (inj W) where
  obj s := (s.1,F.obj s.2)
  map f := (f.1,F.map f.2)
  ident s := Prod.ext rfl (F.ident s.2)
  comp f g := Prod.ext rfl (F.comp f.2 g.2)
  keep h := ⟨h.1,F.keep h.2⟩

variable (F : Index V W) (f : Mor Y (A.pull (expand F))) (B : Space (inj W))

def change : Map (Ran.derived A B) (Ran.derived Y (B.pull (expand F))) :=
  (Ran.res (expand F) A B).thenMap (Ran.contramap f _).induce

def piece (i j : Nat) :
    Map (Ran.derived (level A j) (level B i))
      (Ran.derived (level Y j) ((level B i).pull F)) :=
  (Ran.res F _ _).thenMap (Ran.contramap (f.pull (row V j)) _).induce

def face (A : Space (inj W)) {a b : Nat} (u : ord.Hom a b) (x : C.Obj) :
    Map (A.obj (b,x)) (A.obj (a,x)) := A.act (u.val,C.unit x) ⟨u.property,W.unit _⟩

theorem pull_face (A : Space (inj W)) {a b : Nat} (u : ord.Hom a b) (s : D.Obj) :
    face (A.pull (expand F)) u s = face A u (F.obj s) := by
  have h : (expand F).map (x := (a,s)) (y := (b,s)) (u.val,D.unit s) = (u.val,C.unit (F.obj s)) :=
    Prod.ext rfl (F.ident s)
  have e {i j} {l r : (delta C).hom i j} (g : (inj W).has l) (k : (inj W).has r) (w : l = r) :
      A.act l g = A.act r k := by cases w; rfl
  exact e _ _ h

theorem item (i j : Nat) (r : (Ran.derived (level A j) (level B i)).obj n)
    (p : Ran.Strand V m) (u : Arrow m n) :
    ((piece F f B i j).app r).val p u trivial =
      (Pasting.Functions.pre (f.val (j,p.last)) _).app (r.val (p.post (Ran.parameters F)) u trivial) :=
  congrArg (fun z => ((Ran.contramap (f.pull (row V j)) ((level B i).pull F)).on p).app z)
    (Ran.res_item F r p u)

def comparison : Bifunctor.NatMap (iter A B) (iter Y (B.pull (expand F))) where
  val := piece F f B
  natural := by
    intro a b x y n i j r
    apply Bifunctor.Family.ext
    intro m p u _
    refine (item F f B a b _ p u).trans (Eq.trans ?_ (congrArg
      (Pasting.Functions.change (face Y j p.last) (face (B.pull (expand F)) i p.first)).app
      (item F f B x y r p u)).symm)
    apply Pasting.Map.ext
    intro k w
    have e : (face (A.pull (expand F)) j p.last).app ((f.val _).app w.1) =
        (f.val _).app ((face Y j p.last).app w.1) :=
      (f.natural (x := (y,p.last)) (y := (b,p.last)) (j.val,D.unit p.last) ⟨j.property,V.unit _⟩ w.1).symm
    erw [pull_face F A j p.last] at e
    erw [pull_face F B i p.first]
    exact congrArg (fun z => (face B i (F.obj p.first)).app
      ((r.val (p.post (Ran.parameters F)) u trivial).app (m := k) (z,w.2))) e

theorem kan (A : Space (inj W)) (k : ∀ s, KanObject (B.obj s)) (i j : Nat) :
    KanObject ((iter A B).obj i j) :=
  Bifunctor.kan (E := Ran.mapping (level A j) (level B i)) (fun _ _ => Pasting.Functions.object (k _))

end Row
end Positive
end WeakUnits.Theta
