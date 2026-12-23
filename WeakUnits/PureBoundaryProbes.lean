module
public import WeakUnits.BoundaryProbes

@[expose] public section

/-! # The pure globe boundary on the same category of inert faces -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented

namespace Wall
variable {S : Support C} {x y z : C.Obj} {K : SetPre C}

variable {U : Subsite W} (r : Closed S U) (pt : S.globe C.pt) (all : ∀ x, S.globe x → U.mem x)
    (a : Shape U) (b : S.globe a.val) {X : Pre C} {Y : Pre (allowed U)}
open Pasting (simplex SimpIso)

theorem proper {g : Shape U} (i : (allowed U).hom (coord U g) (coord U a)) :
    ((system r).proper (coord U a)).has (x := coord U g) i ↔ (S.proper a.val).has i.val :=
  ((system r).proper_iff (x := coord U g) (z := coord U a) i).trans (S.proper_iff i.val).symm

abbrev border := (system r).proper (coord U a)

theorem member (g : (disc S pt).cat.Obj) {i : C.hom g.val a.val}
    (h : S.inert i) (k : (S.proper a.val).has i) :
    (border r a).has (x := coord U (atShape pt all g)) (project r pt all a g h) :=
  (proper r a (g := atShape pt all g) _).mpr k

def readPure (Y : Pre (allowed U)) :
    Map (space (border r a) Y) ((probes pt a.val).maps (inner r pt all Y)) where
  app t :=
    { val := fun g => ⟨fun w => (Y.obj (coord U (atShape pt all g))).act w.2
        (t.val (x := coord U (atShape pt all g)) _ (member r pt all a g w.1.property.1 w.1.property.2)),
        fun u w => ((Y.obj _).comp u w.2 _).symm⟩
      natural := fun {g j _} _ h w =>
        (congrArg ((Y.obj (coord U (atShape pt all g))).act w.2)
          (t.natural (x := coord U (atShape pt all g)) (y := coord U (atShape pt all j))
            (project r pt all (atShape pt all j) g h) _
            (member r pt all a j w.1.property.1 w.1.property.2))).trans
          ((Y.act (project r pt all (atShape pt all j) g h)).natural w.2 _).symm }
  natural u _ := Mor.ext fun _ _ t => (Y.obj _).comp t.2 u _

def takePure (t : ((probes pt a.val).maps (inner r pt all Y)).obj n) :
    Data (system r) (coord U a) (Y.level n) where
  val := by
    intro g i h k
    cases g with
    | none => cases i
    | some g =>
      exact (t.val ⟨g.val,S.subglobe h b⟩).app
        (⟨i.val,h,(proper r a (g := g) i).mp k⟩,Arrow.ident _)
  res := by
    intro g l i j u v h k f e
    subst i
    cases g with
    | none => cases (show Empty from (allowed U).mul f j)
    | some g =>
      cases l with
      | none => cases j
      | some l =>
        exact t.natural (x := ⟨g.val,S.subglobe u b⟩) (y := ⟨l.val,S.subglobe v b⟩) f.val
          (S.inert_cancel (b := j.val) (a := f.val) v u)
          (⟨j.val,v,(proper r a (g := l) j).mp k⟩,Arrow.ident _)

def pure (Y : Pre (allowed U)) :
    SimpIso (space (border r a) Y) ((probes pt a.val).maps (inner r pt all Y)) where
  to := readPure r pt all a Y
  inv := ⟨fun t => (takePure r pt all a b t).label,by
    intro m n u t
    apply ext
    intro g f h k
    cases g with
    | none => cases f
    | some g =>
      exact ((takePure r pt all a b _).read f h k).trans
        (((t.val ⟨g.val,S.subglobe h b⟩).natural u
          (⟨f.val,h,(proper r a (g := g) f).mp k⟩,Arrow.ident _)).trans
            (congrArg ((Y.obj (some g)).act u) ((takePure r pt all a b t).read f h k).symm))⟩
  left t := by
    apply ext
    intro g f h k
    cases g with
    | none => cases f
    | some g =>
      exact ((takePure r pt all a b ((readPure r pt all a Y).app t)).read f h k).trans
        ((Y.obj (some g)).ident _)
  right t := Mor.ext fun g _ w => (congrArg ((Y.obj (coord U (atShape pt all g))).act w.2)
    ((takePure r pt all a b t).read (project r pt all a g w.1.property.1)
      w.1.property.1 (member r pt all a g w.1.property.1 w.1.property.2))).trans
      ((t.val g).natural w.2 (w.1,Arrow.ident _)).symm

end Wall


end Augmented
end
end WeakUnits.Theta.Positive
