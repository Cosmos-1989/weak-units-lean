module
public import WeakUnits.SelectedNerve

@[expose] public section

/-! # The opposite composite on every small part of the classifying diagram -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

open Ordinary (RelFun Relative)
open Theta.Indexed (WeakChange)
open Theta.Indexed.SmallTests (full inclusion)
variable {C D : Relative.{1,0}} {I : Type}
namespace Selected
open Rewriting.Construction.Tower.Replacement
open Theta.Indexed (ModelDiagram)
open CutMaps (thenMap)

variable {A : Relative.{0,0}} {F G : RelFun A C}

def diagram (w : WeakChange (C := C) F.toFun G.toFun) {J K}
    (a : Grid A J K) : Transformation (send F a).val (send G a).val :=
  ⟨fun _ _ => w.val _,fun _ _ => w.weak _,fun h k => w.natural (a.val.act h k)⟩

theorem homotopy (k : WeakLaws C) (w : WeakChange (C := C) F.toFun G.toFun) :
    Homotopic (nerveMap F) (nerveMap G) :=
  .of_edge
    { app := fun x => prism (A := send F x.2) (B := send G x.2) k (diagram w x.2)
        (same _) (thenMap (ordinalMap x.1) Rezk.time)
      nat := fun _ _ _ => rfl }
    rfl rfl

def middle (k : WeakLaws C) {M : Ordinary.Fun A.toCategory C.toCategory}
    (l : WeakChange (C := C) M F.toFun) : RelFun A C where
  toFun := M
  weak {a b} f e := by
    apply k.cancel (l.weak b)
    rw [l.natural]
    exact k.compose (l.weak a) (F.weak f e)

theorem restricted (x : I → withHoms.Obj) :
    Homotopic (nerveMap (expand x))
      (nerveMap ((expand x).follow (realizationFunctor.follow sectionFunctor))) := by
  obtain ⟨M,⟨l⟩,⟨r⟩⟩ := ModelDiagram.realized_span (inclusion x)
  let m := middle withHoms_laws (F := expand x) l
  exact (homotopy withHoms_laws (F := m) (G := expand x) l).symm.trans
    (homotopy withHoms_laws (F := m) (G := (expand x).follow (realizationFunctor.follow sectionFunctor)) r)

theorem realization : Local (Hom.id (nerve withHoms))
    ((nerveMap realizationFunctor).comp (nerveMap sectionFunctor)) :=
  localize (F := realizationFunctor.follow sectionFunctor) restricted

theorem chain {F G : RelFun C C} (a : WeakLaws C) (p : NaturalChain F G) :
    Homotopic (nerveMap F) (nerveMap G) :=
  of_path (p.nervePath a.compose)

theorem through {F : RelFun withHoms C} {Q : RelFun C withHoms}
    (p : NaturalChain (realizationFunctor.follow sectionFunctor) (F.follow Q)) :
    Local (Hom.id (nerve withHoms)) ((nerveMap F).comp (nerveMap Q)) := by
  intro d
  obtain ⟨S,i,e⟩ := realization d
  exact ⟨S,i,e.trans ((chain withHoms_laws p).pre (incl S))⟩

end Selected

end
end WeakUnits.Rezk.Kan
