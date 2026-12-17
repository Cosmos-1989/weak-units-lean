module
public import WeakUnits.RelativeLimitLifts

@[expose] public section

/-! # Strings whose first vertex lies in a cosieve stay in that cosieve -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

def Persistent (J : Category.{0,0}) (H : J.Obj → Prop) :=
  ∀ {x y}, J.Hom x y → H x → H y

namespace String
variable {H : J.Obj → Prop} (p : String J n) (h : Persistent J H)

def focus (w : H p.first) : String (fullCat J H) n where
  obj i a := ⟨p.obj i a,h (p.hom 0 i (Nat.zero_le _) a) w⟩
  hom := p.hom
  unit := p.unit
  comp := p.comp

theorem forget_focus (w : H p.first) : (p.focus h w).post (forget J H) = p := rfl

theorem focus_forget (s : String (fullCat J H) n) :
    (s.post (forget J H)).focus h s.first.property = s := rfl

theorem focus_res (w : H p.first) (u : Arrow m n) :
    (p.focus h w).res u = (p.res u).focus h (h (p.front u) w) := rfl

end String
end WeakUnits.Bar
