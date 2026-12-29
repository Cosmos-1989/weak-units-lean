module
public import WeakUnits.RepresentableTests
public import WeakUnits.SegalRelations

@[expose] public section

/-! # Arrow families with an ordered pair of endpoints -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

/-- A section in one summand, with its two endpoint labels. -/
structure Arrow {C : Theta.Cat} {I : Type} (F : I → I → SetPre C) (x : C.Obj) where
  src : I
  dst : I
  val : (F src dst).obj x

namespace Arrow
variable {C : Theta.Cat} {I : Type} {F : I → I → SetPre C} {u v w : C.Obj} {a b : I}

def res (f : C.hom u v) (s : Arrow F v) : Arrow F u :=
  ⟨s.src,s.dst,(F _ _).res f s.val⟩

abbrev total (F : I → I → SetPre C) : SetPre C where
  obj := Arrow F
  res := res
  ident s := congrArg (mk s.src s.dst) ((F _ _).ident _)
  comp f g s := congrArg (mk s.src s.dst) ((F _ _).comp f g _)

theorem inj {t t' : (F a b).obj u} (e : mk (F := F) a b t = mk a b t') : t = t' :=
  eq_of_heq (mk.inj e).2.2

def get (s : Arrow F u) (p : s.src = a) (q : s.dst = b) : (F a b).obj u :=
  p ▸ q ▸ s.val

theorem pack (s : Arrow F u) (p : s.src = a) (q : s.dst = b) :
    mk (F := F) a b (s.get p q) = s := by cases p; cases q; rfl

theorem untag {s : Arrow F u} (p : s.src = a) (q : s.dst = b)
    {t : (F a b).obj u} (e : mk (F := F) a b t = s) : t = s.get p q :=
  inj (e.trans (pack s p q).symm)

def tag : NatMap (total F) (discrete C (I × I)) :=
  ⟨fun s => (s.src,s.dst),fun _ _ => rfl⟩

variable {S : Support C}

theorem same (c : Strings.ConstantOn S) (r : Label (S.core u) (total F)) :
    ∃ i j : I, ∀ {v : C.Obj} (f : C.hom v u) h, (r.val f h).src = i ∧ (r.val f h).dst = j := by
  obtain ⟨t,e⟩ := (c u _).onto (r.post tag)
  refine ⟨t.point.1,t.point.2,?_⟩
  intro v f h
  have p : ((r.val f h).src,(r.val f h).dst) = t.point :=
    (Label.at_eq e f h).symm.trans (t.repr f).symm
  exact ⟨congrArg Prod.fst p,congrArg Prod.snd p⟩

def trim (r : Label (S.core u) (total F))
    (h : ∀ {v : C.Obj} (f : C.hom v u) e, (r.val f e).src = a ∧ (r.val f e).dst = b) :
    Label (S.core u) (F a b) where
  val f e := (r.val f e).get (h f e).1 (h f e).2
  natural := by
    intro x y f g e
    apply inj (F := F)
    exact (pack _ _ _).trans ((r.natural f g e).trans
      (congrArg (res f) (pack (r.val g e) (h g e).1 (h g e).2)).symm)

theorem strict (c : Strings.ConstantOn S) (h : ∀ a b, StrictSegal S (F a b)) :
    StrictSegal S (total F) := by
  intro x
  apply bij_unique
  · rintro ⟨a,b,t⟩ ⟨a',b',t'⟩ e
    obtain ⟨y,f,g⟩ := Strings.core_point c x
    have p : a = a' := congrArg Arrow.src (Label.at_eq e f g)
    have q : b = b' := congrArg Arrow.dst (Label.at_eq e f g)
    cases p; cases q
    exact congrArg (mk a b) ((h a b x).separated fun i j => inj (F := F) (Label.at_eq e i j))
  intro r
  obtain ⟨a,b,w⟩ := same c r
  obtain ⟨t,p⟩ := (h a b x).onto (trim r w)
  refine ⟨⟨a,b,t.point⟩,Label.ext fun f g => ?_⟩
  exact (congrArg (mk (F := F) a b) ((t.repr f).trans (Label.at_eq p f g))).trans
    (pack (r.val f g) (w f g).1 (w f g).2)

end Arrow
end
end WeakUnits.StrictTower
