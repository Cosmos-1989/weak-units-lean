module
public import WeakUnits.FibreRelations

@[expose] public section

/-! # Transport of a vertical edge when both endpoints move along the same base edge -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Arc
variable {p : Map X Y} {a b c : X.obj 0} {u v : X.obj 1} {i : Fin 2}

def Across (p : Map X Y) (a b : X.obj 0) := (graph p).edge a b

theorem Across.refl (p : Map X Y) (a : X.obj 0) : Across p a a := (graph p).deg a

theorem Across.rel (d : Across p a b) : Rel p a b := Components.Path.step d

theorem pull_end (a : X.obj 1) (i : Fin 2) (n) :
    X.constant (atEnd a i) n = X.act (const i n) a := X.comp (Arrow.drop n) _ _

open Track

def bars (u v : X.obj 1) : PartialMap (line ends) X where
  val z _ := X.act z.2 (if Arrow.first z.1 = 0 then u else v)
  natural := by
    rintro m n g ⟨t,s⟩ (e|e)
    · change t = const 0 n at e
      subst t
      exact (X.comp g s u).symm
    · change t = const 1 n at e
      subst t
      exact (X.comp g s v).symm

def across (u : X.obj 1) : PartialMap (full (simplex 1)) X :=
  ⟨fun t _ => X.act t u,fun g t _ => (X.comp g t _).symm⟩

def constantSide (u : X.obj 1) : PartialMap (line (full (simplex 1))) X :=
  ⟨fun t _ => X.act t.2 u,fun g t _ => (X.comp g t.2 _).symm⟩

theorem slide (k : KanFibration p) (h : p.app u = p.app v) (i j : Fin 2)
    (a : Across p (atEnd u i) (atEnd v i)) :
    Across p (atEnd u j) (atEnd v j) := by
  obtain ⟨w,l,r,b⟩ := a
  let inc : Below ends (full _) := fun _ _ => trivial
  have s : Track.along (bars u v) i = (across w).restr inc := by
    apply PartialMap.ext
    rintro n t (e|e)
    · subst t
      exact (pull_end u i n).symm.trans ((congrArg (fun x => X.constant x n) l.symm).trans
        (pull_end w 0 n))
    subst t
    exact (pull_end v i n).symm.trans ((congrArg (fun x => X.constant x n) r.symm).trans
      (pull_end w 1 n))
  have sides : (bars u v).post p = (constantSide (p.app u)).restr (mono inc) := by
    apply PartialMap.ext
    rintro n ⟨t,s⟩ (e|e)
    · change t = const 0 n at e
      subst t
      exact p.natural s u
    change t = const 1 n at e
    subst t
    exact (p.natural s v).trans (congrArg (Y.act s) h.symm)
  have start : (across w).post p = Track.along (constantSide (p.app u)) i := by
    apply PartialMap.ext
    intro n t _
    have e := (congrArg p.app l).trans (natural p u i)
    exact (p.natural t w).trans ((congrArg (Y.act t) (b.atEnd 0)).trans
      ((Y.constant_natural _ t).trans ((congrArg (fun x => Y.constant x _) e).trans
        (pull_end _ i n))))
  obtain ⟨q,d,_,m⟩ := Track.lift k inc i _ _ _ s sides start
  let z := q.val (m := 1) (Arrow.ident 1,const j 1) trivial
  have e (r) (a : ends.has (const r 0)) :
      atEnd z r = (bars u v).val (m := 0) (const r 0,const j 0) a :=
    (q.natural (const r 0) (Arrow.ident 1,const j 1) trivial).symm.trans (val_eq d (const r 0,const j 0) a)
  exact ⟨z,e _ (.inl rfl),e _ (.inr rfl),_,(val_eq m (Arrow.ident 1,const j 1) trivial).trans
    (pull_end (p.app u) j 1).symm⟩

end Arc
end WeakUnits.Pasting
