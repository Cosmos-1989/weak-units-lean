module
public import WeakUnits.IndexedFamilyUnits

@[expose] public section

/-! # Resolving the diagrams over their labelled bases, compatibly with all index maps -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
variable {P : Condition}
open Positive.Row (replace replace_equiv replace_natural fibrantMap fibrantModel replace_fibrant)

namespace IndexedFamily

def forget (M : IndexedFamily B Ready) : IndexedFamily B LocallyConstant where
  parameter := M.parameter
  rows := M.rows
  proj := M.proj
  over := M.over
  good i := ⟨fun _ => Site.object_kan (source_fibrant (M.good i).1) _,
    local_of_cartesian (M.good i).2⟩

def resolveRows (M : IndexedFamily B P) : Indexed.Target (shape C) delta where
  obj i := fibrantModel (M.rows.obj i)
  res u := fibrantMap (M.rows.res u)
  one {i _ _} x :=
    have t : M.rows.res (C.unit i) = Transform.id _ := Transform.ext fun _ _ _ => M.rows.one _
    SmallObject.apply_eq (congrArg fibrantMap t) x
  mul u v x :=
    have t : (M.rows.res v).thenMap (M.rows.res u) = M.rows.res (C.mul u v) :=
      Transform.ext fun _ _ _ => M.rows.mul u v _
    SmallObject.apply_eq (congrArg fibrantMap t) x

def resolve (M : IndexedFamily B LocallyConstant) : IndexedFamily B Ready where
  parameter := M.parameter
  rows := resolveRows M
  proj i := cover (M.proj i)
  over u := cover_natural _ _ (M.over u)
  good i := ⟨cover_injective _ (M.good i).1,(cover_cartesian (M.good i).1).mp (M.good i).2⟩

variable {M N : IndexedFamily B LocallyConstant}

def resolvedMap (f : M.Hom N) : M.resolve.Hom N.resolve where
  base := f.base
  val i := fibrantMap (f.val i)
  natural u := congrArg fibrantMap (f.natural u)
  over i := cover_natural _ _ (f.over i)

theorem resolved_iff (f : M.Hom N) : Weak (resolvedMap f) ↔ Weak f := by
  apply and_congr_right
  intro _
  refine forall_congr' fun i => forall_congr' fun n => forall_congr' fun x => ?_
  let y := ((B.map f.base).val i).app x
  have e : (atStalk _ (covers (M.proj i)) x).thenMap ((resolvedMap f).on i x) =
      (f.on i x).thenMap (atStalk _ (covers (N.proj i)) y) :=
    Map.ext fun z => Subtype.ext (SmallObject.apply_eq (replace_natural (f.val i)) z.val)
  have h := cover_at (M.proj i) (M.good i).1 x
  have k := cover_at (N.proj i) (N.good i).1 y
  exact ⟨fun w => HEquiv.cancel_right k (e ▸ h.comp w),
    fun w => HEquiv.cancel_left h (e.symm ▸ w.comp k)⟩

end IndexedFamily

end
end WeakUnits.Theta.Bisimplex.Total.Families
