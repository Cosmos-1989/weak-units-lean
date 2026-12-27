module
public import WeakUnits.JointPureModel

@[expose] public section

/-! # Transport of an entire weak chain to a common fibrant diagram -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section
variable {J : Category.{0,0}} {a b c : J.Obj}

def applyFunctor {C D : Relative.{1,0}} (X : Ordinary.Fun J C.toCategory) (F : RelFun C D) :
    Ordinary.Fun J D.toCategory where
  obj x := F.obj (X.obj x)
  map f := F.map (X.map f)
  one a := (congrArg (fun v => F.map v) (X.one a)).trans (F.one _)
  mul f g := (congrArg (fun v => F.map v) (X.mul f g)).trans (F.mul _ _)

namespace CompleteDiagram
variable (X Y : CompleteDiagram J)

def change (v : WeakChange (C := models) X Y) : Change X.pure Y.pure where
  val a := pureMap (v.val a)
  natural := by
    rintro a b (_|x) n f t
    · cases t
    exact congrArg (fun q : Transform (X.source b) (Y.source a) =>
      (q.val x.val).app t) (v.natural f)

theorem weak (v : WeakChange (C := models) X Y) :
    ∀ a x, HEquiv (((change X Y v).val a).val x)
  | _, none => JointSite.identity _
  | a, some x => v.weak a x.val

abbrev post (F : RelFun models models) : CompleteDiagram J := applyFunctor X F

def component {F G : RelFun models models}
    (p : Leg (Ordinary.restrict F (fun _ => True)) (Ordinary.restrict G (fun _ => True))) :
    WeakChange (C := models) (X.post F) (X.post G) where
  val a := p.atObj (X.obj a)
  weak a := p.we (X.obj a)
  natural {a b} f := p.square ⟨X.obj a,X.obj b,X.map f⟩ trivial

theorem represent {F G : RelFun models models} (p : Rezk.NaturalChain F G) :
    JointSite.HasMap X.fibrant (X.post F).packed ↔
      JointSite.HasMap X.fibrant (X.post G).packed := by
  induction p with
  | step e =>
    exact JointSite.across X.inj (JointSite.transform (change _ _ (X.component e)))
      (JointSite.pointwise _ (weak _ _ (X.component e)))
  | refl => exact Iff.rfl
  | rev _ h => exact h.symm
  | join _ _ l r => exact l.trans r

structure Comparison (Y : CompleteDiagram J) {R : Target (opposite J) (siteCat 4)}
    (H : Common R) where
  arrow : Change Y.pure R
  equiv : ∀ a t, HEquiv ((arrow.val a).val (Augmented.coord (region 4) t))

def Comparison.present {R : Target (opposite J) (siteCat 4)} {H : Common R}
    {Y : CompleteDiagram J} (s : Comparison Y H) (a : J.Obj) :
    Presents (Y.source a) (R.obj a) :=
  ⟨(H.presents a).fibrant,s.arrow.val a,s.equiv a⟩

def standard : Comparison X X.common :=
  ⟨JointSite.rows (Row.replace X.packed),fun _ _ => Row.replace_equiv X.packed _⟩

def sections : Comparison (X.post (sectionFunctor.follow realizationFunctor)) X.common :=
  let s := (X.represent section_chain).mp ⟨Row.replace X.packed,Row.replace_equiv X.packed⟩
  ⟨JointSite.rows s.choose,fun _ _ => s.choose_spec _⟩

end CompleteDiagram

end
end WeakUnits.Theta.Indexed
