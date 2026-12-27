module
public import WeakUnits.NativeRecognition
public import WeakUnits.OutputMarks

@[expose] public section

/-! # A row of the strict positive nerve as a tuple of hom diagrams -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < directions} {T : Pre (theta (n+1))} {e : A.Ends}
    {R H : (theta n).Obj} {k : Nat}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

abbrev pairAt (A : Layer S) (a : B) : A.X a → A.X a → A.Ends := bd
abbrev RowAt (N : System A.next (site n)) (s : Names (A.X a) l) :=
  links N.space (pairAt A a) s

abbrev Content (N : System A.next (site n)) (s : Names (A.X a) l) (t : (theta n).Obj) :=
  ∀ j : Fin l, (N.atShape t).X (bd (s j.castSucc) (s j.succ))

def names (v : String N a (block l t)) : Names (A.X a) l :=
  fun i => v.node i.val (Nat.le_of_lt_succ i.isLt)

def pack (s : Names (A.X a) l) (v : Content N s t) : String N a (block l t) where
  node i b := s ⟨i,Nat.lt_succ_of_le b⟩
  cell := v

theorem pack_inj (s : Names (A.X a) l) {v w : Content N s t}
    (e : pack s v = pack s w) : v = w :=
  eq_of_heq (String.mk.inj e).2

variable (h : d < directions)
theorem admissible (u : Face l m) {f : (theta n).hom r t} (p : (site n).has f) :
    (site n).step.has (uniform u.val f) := ⟨u.property,fun _ _ _ => p⟩

def reduce (u : Face l m) (f : (theta n).hom r t) (p : (site n).has f)
    (s : Names (A.X a) m) (v : Content N s t) : Content N (sub s u) r :=
  ((pack s v).along h (uniform u.val f) (admissible u p)).cell

theorem reduce_id (s : Names (A.X a) m) (v : Content N s t) :
    reduce h (ord.one m) _ ((site n).unit t) s v = v := by
  apply pack_inj s
  have c {f : Theta.Hom (block m t) (block m t)} (p : (site n).step.has f)
      (u : f = Theta.unit (block m t)) : (pack s v).along h f p = pack s v := by
    subst f
    exact String.along_unit _ _
  exact c (admissible (ord.one m) ((site n).unit t)) (Rect.block_unit m t)

theorem reduce_comp (u : Face l m) (v : Face m g)
    (f : (theta n).hom r s) (k : (theta n).hom s t) (p : (site n).has f) (b : (site n).has k)
    (w : Names (A.X a) g) (d : Content N w t) :
    reduce h u f p (sub w v) (reduce h v k b w d) =
      reduce h (ord.mul u v) ((theta n).mul f k) ((site n).comp p b) w d := by
  apply pack_inj _
  have c {f g : Theta.Hom (block l r) (block _ t)} (p : (site n).step.has f)
      (q : (site n).step.has g) (u : f = g) :
      (pack w d).along h f p = (pack w d).along h g q := by cases u;rfl
  exact (String.along_comp h _ (admissible v b) (pack w d) _ (admissible u p)).trans
    (c _ _ (Rect.block_mul _ _ _ _).symm)

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
