module
public import WeakUnits.JointIndexSite

@[expose] public section

/-! # Indexing a presheaf by the rows of the product site -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive
namespace JointSite
variable {Z W : Pre (site J C)}

def row (Z : Pre (site J C)) (a : J.Obj) : Pre C where
  obj x := Z.obj (atPair a x)
  act f := Z.act (pair (J.one a) f)
  ident s := Z.ident s
  comp := by
    intro x y z n f g t
    have u := act_comp Z (J.one a) (J.one a) f g t
    rw [J.left] at u
    exact u

def reindex (Z : Pre (site J C)) (i : J.Hom a b) : Transform (row Z b) (row Z a) where
  val x := Z.act (pair i (C.unit x))
  natural := by
    intro x y n f t
    have u := act_comp Z i (J.one b) (C.unit x) f t
    have v := act_comp Z (J.one a) i f (C.unit y) t
    rw [J.right,C.left] at u
    rw [J.left,C.right] at v
    exact u.trans v.symm

def view (Z : Pre (site J C)) : Target J C where
  obj := row Z
  res := reindex Z
  one t := Z.ident t
  mul := by
    intro a b c x n i j t
    have u := act_comp Z i j (C.unit x) (C.unit x) t
    rw [C.left] at u
    exact u

def restrict (g : Transform Z W) : Change (view Z) (view W) where
  val a := ⟨fun x => g.val (atPair a x),fun f t => g.natural (pair (J.one a) f) t⟩
  natural i t := g.natural (pair i (C.unit _)) t

def entries (T : Target J C) : (site J C).Obj → Simp
  | none => Pasting.discrete Empty
  | some p => (T.obj p.1).obj p.2

def move (T : Target J C) : ∀ {u v : (site J C).Obj}, (site J C).hom u v →
    Map (entries T v) (entries T u)
  | _, none, _ => ⟨fun t => Empty.elim t,fun _ t => Empty.elim t⟩
  | none, some _, f => nomatch f
  | some p, some q, f => ((T.obj q.1).act f.2).thenMap ((T.res f.1).val p.2)

def bundle (T : Target J C) : Pre (site J C) where
  obj := entries T
  act := move T
  ident := by
    rintro (_|⟨a,x⟩) n t
    · cases t
    exact (T.one _).trans ((T.obj a).ident t)
  comp := by
    intro x y z n f g t
    cases z with
    | none => cases t
    | some z =>
      cases y with
      | none => cases g
      | some y =>
        cases x with
        | none => cases f
        | some x =>
          exact (congrArg ((T.res f.1).val x.2).app
            ((T.res g.1).natural f.2 (((T.obj z.1).act g.2).app t)).symm).trans
              ((T.mul f.1 g.1 _).trans (congrArg ((T.res (J.mul f.1 g.1)).val x.2).app
                ((T.obj z.1).comp f.2 g.2 t)))

def transform (u : Change S T) : Transform (bundle S) (bundle T) where
  val
    | none => Pasting.identity _
    | some p => (u.val p.1).val p.2
  natural := by
    rintro (_|x) (_|y) n f t
    · cases t
    · cases f
    · cases t
    exact (u.natural f.1 _).trans
      (congrArg ((T.res f.1).val x.2).app ((u.val y.1).natural f.2 t))

end JointSite

end
end WeakUnits.Theta.Indexed
