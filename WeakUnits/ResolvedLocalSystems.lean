module
public import WeakUnits.SimplicialSections

@[expose] public section

/-! # From local systems to cartesian diagrams and back on every simplex -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}
namespace SimplexIndex
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
open Positive.Row (replace replace_equiv replace_natural fibrantMap fibrantModel replace_fibrant
  replace_iff fibrant_id fibrant_comp)

def resolve (q : Transform X (base S)) (h : Columns X) (d : Local q) : Diagram S :=
  ⟨fibrantModel X,cover q,cover_injective q h,(cover_cartesian h).mp d⟩

def write (S : Simp) : RelFun (systems S) (diagrams S) where
  obj D := resolve (index D.val) (columns D.property) (locally_constant D.property)
  map {D E} f := ⟨fibrantMap (gathered f),cover_natural (q := index D.val)
    (r := index E.val) (gathered f) (identity S) rfl⟩
  one _ := rfl
  mul _ _ := rfl
  weak {D E} f h n := (replace_iff (gathered f) n).mpr
    (Families.add_equiv (fun x : S.obj n => h ⟨n,x⟩)
      (fun _ => D.property.kan _) (fun _ => E.property.kan _))

def insertSections (D : Values S) := chain (insert D) (induced _ (covers (index D)))

theorem insertSections_equiv {D : Values S} (h : Good D) (x : Cell S) :
    HEquiv ((insertSections D).val x) :=
  (HEquiv.of_iso (recover D x)).comp (cover_at _ (columns h) x.2)

def returnValues (S : Simp) :
    Ordinary.Change (.identity (systems S)) ((write S).follow (read S)) where
  val D := insertSections D.val
  weak D := insertSections_equiv D.property
  natural {D E} f := by
    apply change_ext
    intro x
    apply Map.ext
    intro n t
    exact Subtype.ext (SmallObject.apply_eq (replace_natural (gathered f)).symm
      (⟨x.2,t⟩ : ((gather D.val).obj x.1).obj n))

end SimplexIndex
end Total
end
end WeakUnits.Theta.Bisimplex
