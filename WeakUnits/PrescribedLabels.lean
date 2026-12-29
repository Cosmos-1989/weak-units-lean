module
public import WeakUnits.FibreCorrespondence

@[expose] public section

/-! # Retaining every label of a family on the original subobject -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {F : Family D.toSimp (labels V)} {q : Map Y B}
abbrev Match (F : Family D.toSimp (labels V)) (q : Map Y B) :=
  Correspondence D.incl (identity D.toSimp) (fst F) q
namespace Match
variable (r : Match F q)

def old (y : Y.obj n) (h : D.has (q.app y)) : F.toSimp.obj n :=
  r.recover.app ⟨⟨q.app y,h⟩,y,rfl⟩

theorem base (y : Y.obj n) (h : D.has (q.app y)) :
    (fst F).app (old r y h) = ⟨q.app y,h⟩ :=
  (r.under ⟨⟨q.app y,h⟩,y,rfl⟩).symm

theorem natural (u : Arrow m n) (y : Y.obj n) (h : D.has (q.app y))
    (k : D.has (q.app (Y.act u y))) :
    old r (Y.act u y) k = F.toSimp.act u (old r y h) :=
  by
    refine Eq.trans ?_ (r.recover.natural u ⟨⟨q.app y,h⟩,y,rfl⟩)
    exact congrArg r.recover.app (Fork.Pair.ext (Subtype.ext (q.natural u y)) rfl)

def new (x : F.toSimp.obj n) : Y.obj n :=
  r.send.app ⟨(fst F).app x,x,rfl⟩

theorem new_base (x : F.toSimp.obj n) :
    q.app (new r x) = ((fst F).app x).val := (r.over ⟨_,x,rfl⟩).symm

theorem new_old (y : Y.obj n) (h : D.has (q.app y)) : new r (old r y h) = y :=
  by
    refine Eq.trans ?_ (r.forth ⟨⟨q.app y,h⟩,y,rfl⟩)
    exact congrArg r.send.app (Fork.Pair.ext (base r y h) rfl)

theorem old_new (x : F.toSimp.obj n) (h : D.has (q.app (new r x))) :
    old r (new r x) h = x :=
  by
    refine Eq.trans ?_ (r.back ⟨_,x,rfl⟩)
    exact congrArg r.recover.app (Fork.Pair.ext (Subtype.ext (new_base r x)) rfl)

open Classical in
def tag (t : Tags Y V) : Tags Y V :=
  fun y => if h : D.has (q.app y) then value ((snd F).app (old r y h)) else t y

theorem agree (t : Tags Y V) (y : Y.obj n) (h : D.has (q.app y)) :
    (label (tag r t)).app y = (snd F).app (old r y h) := by
  funext m u
  have k : D.has (q.app (Y.act u y)) := (q.natural u y).symm ▸ D.stable u h
  change tag r t (Y.act u y) = _
  rw [tag,dite_eq_left k,natural r u y h k]
  rfl

end Match
end
end WeakUnits.Pasting.Horn.Classifier
