module
public import WeakUnits.RecursiveFunctors

@[expose] public section

/-! # Naturality on marked strings of prescribed vertices -/
namespace WeakUnits.Cells.Native.Labels.Arrays
open Theta Theta.Site Theta.Positive Theta.Strings
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags oneLink)
open Unital.Extension.Pin (unitStep)
open Realization (insert realize send Pointwise)
open Pasting (HEquiv)
noncomputable section
variable {B C : Type} {n d l k : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {a : B} {A : Layer S} {A' : Layer T}
    {N : System A.next (site n)} {N' : System A'.next (site n)}
    {h : d < 4} {p : Step f A A'} {m : Map p.next N N'} {x y z : A.X a}
    {D : FamilyOf N} {D' : FamilyOf N'} (e : Preserves m D D')
    {t : (theta n).Obj}
namespace ChangeRows

def names (p : Step f A A') (s : Names (A.X a) l) : Names (A'.X (f.map a)) l :=
  fun i => p.val a (s i)

def map (e : Preserves m D D') (s : Names (A.X a) l) :
    Marking.Hom (tag D s) (tag D' (names p s)) where
  map :=
    { val := fun t => ⟨fun v j => (m.atShape t).val _ (v j),fun _ _ => rfl⟩
      natural := fun g c v => funext fun j => m.natural g c (v j) }
  keep := fun i v k j => e _ i (v j) (k j)

theorem reduce_map (h : d < 4) (s : Names (A.X a) l) (u : Face k l) (v : Content N s t) :
    (fun j : Fin k => (m.atShape t).val _ (reduce h u _ ((site n).unit t) s v j)) =
      reduce h u _ ((site n).unit t) (names p s) (N := N')
        (fun j => (m.atShape t).val _ (v j)) := by
  apply pack_inj (names p (sub s u))
  exact (String.extendMap m h).natural _ (admissible u ((site n).unit t)) (pack s v)

variable (w : Closed h D a) (w' : Closed h D' (f.map a))

theorem cut_map (s : Names (A.X a) l) (u : Face k l) :
    ((table h w).cut u s).seq (map e (sub s u)) =
      (map e s).seq ((table h w').cut u (names p s)) :=
  Marking.Hom.ext (Mor.ext fun _ _ v => reduce_map (m := m) h s u v)

theorem one_map (s : Names (A.X a) 1) :
    (oneLink D (pairAt A a) s).seq (arrowAt e (bd (s 0) (s 1))) =
      (map e s).seq (oneLink D' _ (names p s)) :=
  Marking.Hom.ext (Mor.ext fun _ _ _ => rfl)

end ChangeRows
end
end WeakUnits.Cells.Native.Labels.Arrays
