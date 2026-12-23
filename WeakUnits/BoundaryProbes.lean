module
public import WeakUnits.ProperAssembly

@[expose] public section

/-! # The full globe boundary as maps out of the diagram of its proper inert faces -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented

namespace Wall
variable {S : Support C} {x y z : C.Obj} {K : SetPre C}

open Pasting (simplex SimpIso)
variable (pt : S.globe C.pt)

def probes (x : C.Obj) : Space (disc S pt).arrows where
  obj g := Pasting.discrete {f : C.hom g.val x // S.inert f ∧ (S.proper x).has f}
  act f h := ⟨fun p => ⟨C.mul f p.val,S.inert_mul h p.property.1,
    (S.proper x).stable f p.property.2⟩,fun _ _ => rfl⟩
  ident p := Subtype.ext (C.left p.val)
  comp f g _ _ p := Subtype.ext (C.assoc f g p.val).symm

def read (x : C.Obj) (T : Pre C) :
    Map (space (S.proper x) T) ((probes pt x).maps (outer pt T)) where
  app a :=
    { val := fun g => ⟨fun t => (T.obj g.val).act t.2 (a.val t.1.val t.1.property.2),
        fun u t => ((T.obj g.val).comp u t.2 _).symm⟩
      natural := fun {g _ _} f _ t => (congrArg ((T.obj g.val).act t.2)
        (a.natural f t.1.val t.1.property.2)).trans ((T.act f).natural t.2 _).symm }
  natural u _ := Mor.ext fun g _ t => (T.obj g.val).comp t.2 u _

variable (b : S.globe x)

def take {T : Pre C} (a : ((probes pt x).maps (outer pt T)).obj n) :
    Data S x (T.level n) where
  val i h k := (a.val ⟨_,S.subglobe h b⟩).app (⟨i,h,k⟩,Arrow.ident _)
  res := by
    intro g l i j u v h k f e
    subst i
    exact a.natural (x := ⟨g,S.subglobe u b⟩) (y := ⟨l,S.subglobe v b⟩)
      f (S.inert_cancel v u) (⟨j,v,k⟩,Arrow.ident _)

def ordinary (T : Pre C) :
    SimpIso (space (S.proper x) T) ((probes pt x).maps (outer pt T)) where
  to := read pt x T
  inv := ⟨fun a => (take pt b a).label,by
    intro m n u a
    apply ext
    intro g f h k
    exact ((take pt b _).read f h k).trans (((a.val ⟨g,S.subglobe h b⟩).natural u
      (⟨f,h,k⟩,Arrow.ident _)).trans (congrArg ((T.obj g).act u) ((take pt b a).read f h k).symm))⟩
  left a := ext fun f h k => ((take pt b ((read pt x T).app a)).read f h k).trans
    ((T.obj _).ident _)
  right a := Mor.ext fun g _ t => (congrArg ((T.obj g.val).act t.2)
    ((take pt b a).read t.1.val t.1.property.1 t.1.property.2)).trans
      ((a.val g).natural t.2 (t.1,Arrow.ident _)).symm

end Wall


end Augmented
end
end WeakUnits.Theta.Positive
