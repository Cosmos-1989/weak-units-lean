module
public import WeakUnits.SegalRelations
public import WeakUnits.IncidenceNerve

@[expose] public section

/-! # Retaining both object labels on a path of a free computad -/
namespace WeakUnits.Interval.Enriched
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath
variable {C : Cat} {A B D : Enriched C} {x y z : C.Obj} {X Y : Shape C} {m n : Nat}
open Rewriting
namespace Boundary
variable {E : Type} {G : Incidence E} (L : Boundary A G)

def legalPairs : PairCondition A.hom (discrete C (G.Obj × G.Obj)) where
  valid a p := G.Walk p.1 (L.word a) p.2
  res f _ _ h := (L.restrict f _ _ _).mpr h

def paths : SetPre C := L.legalPairs.family

theorem strict_paths {S : Support C} (c : ConstantOn S) (k : StrictSegal S A.hom) :
    StrictSegal S L.paths :=
  L.legalPairs.strict k (fun x => c x _) (L.legalPairs.local_of_reflect c
    (fun f a p => (L.restrict f a p.1 p.2).mp))

def start (a : L.paths.obj x) : A.Obj × G.Obj := (A.src a.val.1,a.val.2.1)
def final (a : L.paths.obj x) : A.Obj × G.Obj := (A.dst a.val.1,a.val.2.2)

def idle {x} (p : A.Obj × G.Obj) : L.paths.obj x :=
  ⟨(A.unit p.1,p.2,p.2),by
    change G.Walk _ (L.word (A.unit _)) _
    rw [L.unit]
    exact .nil _⟩

theorem start_idle (o) : L.start (L.idle (x := x) o) = o := Prod.ext (A.src_unit _) rfl
theorem final_idle (o) : L.final (L.idle (x := x) o) = o := Prod.ext (A.dst_unit _) rfl

variable {L} {a b c : L.paths.obj x}

theorem join_legal (h : L.final a = L.start b) :
    G.Walk a.val.2.1 (L.word (A.mul a.val.1 b.val.1)) b.val.2.2 := by
  have u : a.val.2.2 = b.val.2.1 := congrArg Prod.snd h
  have v : G.Walk a.val.2.1 (L.word a.val.1) a.val.2.2 := a.property
  rw [u] at v
  rw [L.mul _ _ (congrArg Prod.fst h)]
  exact v.append b.property

noncomputable def catPaths (L : Boundary A G) (a b : L.paths.obj x) : L.paths.obj x := by
  classical
  exact if h : L.final a = L.start b then
    ⟨(A.mul a.val.1 b.val.1,a.val.2.1,b.val.2.2),join_legal h⟩ else a

theorem cat_eq (h : L.final a = L.start b) :
    L.catPaths a b = ⟨(A.mul a.val.1 b.val.1,a.val.2.1,b.val.2.2),join_legal h⟩ :=
  dite_eq_left h

theorem val_cat (h : L.final a = L.start b) :
    (L.catPaths a b).val = (A.mul a.val.1 b.val.1,a.val.2.1,b.val.2.2) :=
  congrArg Subtype.val (cat_eq h)

theorem start_cat (h : L.final a = L.start b) : L.start (L.catPaths a b) = L.start a := by
  rw [cat_eq h]
  exact Prod.ext (A.source (congrArg Prod.fst h)) rfl

theorem final_cat (h : L.final a = L.start b) : L.final (L.catPaths a b) = L.final b := by
  rw [cat_eq h]
  exact Prod.ext (A.target (congrArg Prod.fst h)) rfl

theorem cat_assoc (h : L.final a = L.start b) (k : L.final b = L.start c) :
    L.catPaths (L.catPaths a b) c = L.catPaths a (L.catPaths b c) := by
  apply Subtype.ext
  rw [val_cat ((final_cat h).trans k),val_cat (h.trans (start_cat k).symm),val_cat h,val_cat k]
  exact Prod.ext (A.assoc (congrArg Prod.fst h) (congrArg Prod.fst k)) rfl


theorem start_res (f : C.hom y x) (a : L.paths.obj x) : L.start (L.paths.res f a) = L.start a :=
  Prod.ext (A.domain _ _) rfl

theorem final_res (f : C.hom y x) (a : L.paths.obj x) : L.final (L.paths.res f a) = L.final a :=
  Prod.ext (A.codomain _ _) rfl

theorem res_cat (f : C.hom y x) (a b : L.paths.obj x) (h : L.final a = L.start b) :
    L.paths.res f (L.catPaths a b) = L.catPaths (L.paths.res f a) (L.paths.res f b) := by
  rw [cat_eq ((final_res f a).trans (h.trans (start_res f b).symm)),cat_eq h]
  exact Subtype.ext (Prod.ext (A.mul_res f _ _ (congrArg Prod.fst h)) rfl)

variable (L)

noncomputable def typed : Enriched C where
  connected := A.connected
  Obj := A.Obj × G.Obj
  hom := L.paths
  src := L.start
  dst := L.final
  unit := L.idle
  mul := L.catPaths
  src_unit := L.start_idle
  dst_unit := L.final_idle
  source := start_cat
  target := final_cat
  left a := by
    rw [cat_eq (L.final_idle _)]
    exact Subtype.ext (Prod.ext (A.left _) rfl)
  right a := by
    rw [cat_eq (L.start_idle _).symm]
    exact Subtype.ext (Prod.ext (A.right _) rfl)
  assoc := cat_assoc
  domain := start_res
  codomain := final_res
  id_res f o := Subtype.ext (Prod.ext (A.id_res f o.1) rfl)
  mul_res := res_cat

noncomputable def forget : Functor L.typed A where
  obj := Prod.fst
  hom := L.legalPairs.fst
  src _ := rfl
  dst _ := rfl
  unit _ := rfl
  mul h := congrArg Prod.fst (val_cat h)

end Boundary
end WeakUnits.Interval.Enriched
