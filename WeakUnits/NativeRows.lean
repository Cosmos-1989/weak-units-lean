module
public import WeakUnits.NativeArrays

@[expose] public section

/-! # Cutting rows of strings commutes with every positive inner restriction -/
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

variable (h : d < directions)

theorem reduce_inner (f : (theta n).hom r t) (p : (site n).has f)
    (w : Names (A.X a) m) (v : Content N w t) (j : Fin m) :
    reduce h (ord.one m) f p w v j = (N.pull f p).val _ (v j) :=
  (pack w v).singleton h (l := j.val) (x := r) j.isLt
    (String.picked _ (admissible (ord.one m) p) j)

theorem reduce_eq (u : Face l m) {f f' : (theta n).hom r t} {p : (site n).has f}
    {b : (site n).has f'} (e : f = f') (w : Names (A.X a) m) (v : Content N w t) :
    reduce h u f p w v = reduce h u f' b w v := by
  subst f'
  rfl

def part (u : Face l m) (w : Names (A.X a) m) :
    Mor (RowAt N w) (RowAt N (sub w u)) where
  val t := ⟨fun v => reduce h u _ ((site n).unit t) w v,fun _ _ => rfl⟩
  natural := by
    intro r t k f p v
    have e : ((RowAt N w).act f p).app v = reduce h (ord.one m) f p w (t := t) v :=
      (funext (reduce_inner h f p w (N := N) v)).symm
    refine (congrArg (reduce h u _ ((site n).unit r) w (N := N)) e).trans ?_
    refine (reduce_comp h u (ord.one m) _ _ ((site n).unit r) p w (N := N) v).trans ?_
    refine (reduce_eq h u (p := (site n).comp ((site n).unit r) p)
      (b := (site n).comp p ((site n).unit t)) (((theta n).left f).trans ((theta n).right f).symm)
      w (N := N) v).trans ?_
    exact (reduce_comp h (ord.one l) u _ _ p ((site n).unit t) w (N := N) v).symm.trans
      (funext (reduce_inner h f p (sub w u) _))

theorem part_unit (w : Names (A.X a) m) :
    part (N := N) h (ord.one m) w = (RowAt N w).id :=
  Mor.ext fun t _ v => reduce_id h w (N := N) (t := t) v

theorem part_comp (u : Face l m) (v : Face m g) (w : Names (A.X a) g) :
    (part (N := N) h v w).seq (part h u (sub w v)) = part h (ord.mul u v) w :=
  Mor.ext fun t _ z => (reduce_comp h u v _ _ ((site n).unit t) ((site n).unit t)
    w (N := N) z).trans (reduce_eq h _ (b := (site n).unit t) ((theta n).left _) _ _)

theorem factor (u : Face l m) (w : Names (A.X a) m)
    (f : (theta n).hom r t) (p : (site n).has f) (v : Content N w t) :
    ((RowAt N (sub w u)).act f p).app (m := 0) (((part h u w).val t).app v) =
      reduce h u f p w v := by
  refine (funext (reduce_inner h f p (sub w u) (N := N)
    (reduce h u _ ((site n).unit t) w v))).symm.trans ?_
  exact (reduce_comp h (ord.one l) u _ _ p ((site n).unit t) w v).trans
    (reduce_eq h _ ((theta n).right f) _ _)

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
