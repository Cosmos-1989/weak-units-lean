module
public import WeakUnits.ResolvedLocalSystems

@[expose] public section

/-! # Equivalence with all contravariant Kan-valued functors inverting simplex operators -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}
namespace SimplexIndex
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
open Positive.Row (replace replace_equiv replace_natural fibrantMap fibrantModel replace_fibrant
  replace_iff fibrant_id fibrant_comp)

def replacement (S : Simp) : RelFun (diagrams S) (diagrams S) where
  obj M := resolve M.map (fibrant_columns M) (local_of_cartesian M.cartesian)
  map {M N} f := ⟨fibrantMap f.val,cover_natural (q := M.map) (r := N.map)
    f.val (identity S) f.property⟩
  one _ := rfl
  mul _ _ := rfl
  weak f h n := (replace_iff f.val n).mpr (h n)

def intoReplacement (S : Simp) :
    Ordinary.Change (.identity (diagrams S)) (replacement S) where
  val M := ⟨replace M.space,covers M.map⟩
  weak M := replace_equiv M.space
  natural f := Subtype.ext (replace_natural f.val).symm

def flatten (q : Transform X (base S)) : Transform (gather (fibres q)) X :=
  ⟨assemble q,fun _ _ => rfl⟩

theorem flatten_over (q : Transform X (base S)) :
    (flatten q).thenMap q = index (fibres q) := Transform.ext fun _ _ t => t.2.property

def fromGather (S : Simp) :
    Ordinary.Change ((read S).follow (write S)) (replacement S) where
  val M := ⟨fibrantMap (flatten M.map),cover_natural (q := index (fibres M.map)) (r := M.map)
    (flatten M.map) (identity S) (flatten_over M.map)⟩
  weak M n := (replace_iff (flatten M.map) n).mpr (assemble_equiv M.map n)
  natural _ := rfl

theorem local_diagrams (S : Simp) : DiagramInverses (read S) (write S) :=
  ⟨fun _ u => ((Zigzag.step (intoReplacement S)).join (.rev (.step (fromGather S)))).pre u,
    .step (returnValues S)⟩

def familyValues (S : Simp) := (straighten S).follow (read S)
def familyTotal (S : Simp) := (write S).follow (unstraighten S)

theorem system_diagrams (S : Simp) : DiagramInverses (familyValues S) (familyTotal S) :=
  (family_diagrams S).comp (local_diagrams S)

theorem system_localization (S : Simp) : LocalizedInverses (familyValues S) (familyTotal S) :=
  (system_diagrams S).localize_both (bundle_laws S) (laws S) (bundle_ids S) (ids S)

theorem systems_equivalence (S : Simp) : Rezk.Kan.MG.Equivalence (familyValues S) :=
  (system_localization S).infinity

end SimplexIndex
end Total
end
end WeakUnits.Theta.Bisimplex
