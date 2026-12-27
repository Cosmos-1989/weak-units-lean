module
public import WeakUnits.LargeCellEvaluation

@[expose] public section

/-! # Universal lifting property for the supported and full cellular maps -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X Y Z T : Space.{1} n}
variable {G : Test n → Prop} {f : Hom X Y}
namespace Tree
variable {i : Problem G Y}
variable {S : Part X} {a : Input f i}
variable {U : Space.{u} n} {V : Space.{v} n} {g : Hom U V}
namespace Square
variable (d : Square G f S g)

theorem seed_value (x : X.pt p k) (h : S.has x) :
    d.Value (.seed x) (d.top.app ⟨x,h⟩) := by
  refine ⟨dite_eq_left h,fun _ => app_eq d.agree ⟨x,h⟩,?_⟩
  intro q l b s
  exact (dite_eq_left (S.stable b s h)).trans (congrArg some (d.top.nat b s ⟨x,h⟩))

theorem cell_value (e : Ready S a) (q : ∃ w, d.Fits a (d.results a) w) (t : i.space.pt p k) :
    d.Value (plug a t) (q.choose.app t) := by
  refine ⟨d.on_cell q t,fun _ => app_eq (q.choose_spec.2 e) t,?_⟩
  intro r m b s
  rw [e.toMatch.res]
  exact (d.on_cell q _).trans (congrArg some (q.choose.nat b s t))

variable (rlp : Right G g)
include rlp in
theorem total {t : Tree G f p k} (h : Good S t) : ∃ v, d.Value t v := by
  induction h with
  | seed x h => exact ⟨_,d.seed_value x h⟩
  | @node p k i a h e t j ih =>
    have z : Ready S a := ⟨e,h⟩
    rw [← outside a t j]
    exact ⟨_,d.cell_value z (filler ih z (rlp _ i.allowed)) t⟩

def read (t : (stage G f S).pt p k) := (d.total rlp t.property).choose

theorem reads (t : (stage G f S).pt p k) : d.Value t.val (d.read rlp t) :=
  (d.total rlp t.property).choose_spec

def diagonal : Hom (stage G f S) U where
  app := d.read rlp
  nat b s t := Option.some.inj ((d.reads rlp _).1.symm.trans ((d.reads rlp t).2.2 b s))

theorem left : (unit G f S).comp (d.diagonal rlp) = d.top :=
  Hom.ext fun x => Option.some.inj
    ((d.reads rlp ((unit G f S).app x)).1.symm.trans (d.seed_value x.val x.property).1)

theorem right : (d.diagonal rlp).comp g = d.bottom :=
  Hom.ext fun t => (d.reads rlp t).2.1 t.property

end Square

def Orthogonal {B : Space.{w} n} {D : Space.{z} n} (j : Hom B D) (g : Hom U V) :=
  ∀ (a : Hom B U) (b : Hom D V), a.comp g = j.comp b →
    ∃ h : Hom D U, j.comp h = a ∧ h.comp g = b

theorem lift (S : Part X) (f : Hom X Y) (l : Right G g) : Orthogonal (unit G f S) g := by
  intro a b e
  let d : Square G f S g := ⟨a,b,e⟩
  exact ⟨d.diagonal l,d.left l,d.right l⟩

theorem lift_up (f : Hom X Y) (l : Right G g) : Orthogonal (up G f) g := by
  intro a b e
  obtain ⟨h,u,v⟩ := lift (all X) f l ((incl _).comp a) b (congrArg (Hom.comp (incl _)) e)
  exact ⟨h,Hom.ext (fun x => app_eq u ⟨x,trivial⟩),v⟩

end Tree

end
end WeakUnits.Rezk.Kan
