module
public import WeakUnits.LocalizedProducts
public import WeakUnits.LocalizedInclusions

@[expose] public section

/-! # Fixing an ordinary factor in the Segal product -/

namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative)
open Tamsamani Transfer
noncomputable section
variable {A : Relative.{1,0}} (h : Ids A) {x y z : A.Obj}

def putLeft (f : A.Hom x y) (z : A.Obj) :
    Hom (maps h y z) (prod (maps h x y) (maps h y z)) :=
  ⟨fun {_ k} a => ((localizedPoints h x y).app (p := ()) (k := k) f,a),
    fun _ _ _ => Prod.ext ((localizedPoints h x y).nat _ _ f) rfl⟩

def putRight (x : A.Obj) (g : A.Hom y z) :
    Hom (maps h x y) (prod (maps h x y) (maps h y z)) :=
  ⟨fun {_ k} a => (a,(localizedPoints h y z).app (p := ()) (k := k) g),
    fun _ _ _ => Prod.ext rfl ((localizedPoints h y z).nat _ _ g)⟩

def before (f : A.Hom x y) (z : A.Obj) : Hom (maps h y z) (maps h x z) :=
  (putLeft h f z).comp (localizedProduct h x y z)

def after (x : A.Obj) (g : A.Hom y z) : Hom (maps h x y) (maps h x z) :=
  (putRight h x g).comp (localizedProduct h x y z)

end
end WeakUnits.Rezk.Kan.MG
