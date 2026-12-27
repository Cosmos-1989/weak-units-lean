module
public import WeakUnits.StrictMaps
public import WeakUnits.PositiveSpaces

@[expose] public section

/-! # Positive presheaves of globular layers with all lower products -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

theorem assoc_heq (A : Layer S) {l e g r : B}
    (p : S.P i a b l) (q : S.P i l c e) (u : S.P i b c g) (v : S.P i a g r)
    (x : A.X a) (y : A.X b) (z : A.X c) :
    HEq (A.op q (A.op p x y) z) (A.op v x (A.op u y z)) := by
  obtain ⟨k,st,ts⟩ := S.triple p u
  cases S.unique st q
  cases S.unique ts v
  exact heq_of_eq (A.laws.1 p q u v x y z)

theorem rect_heq (A : Layer S) {l e g r h m t : B} (ij : i < j)
    (ab : S.P j a b e) (cl : S.P j c l g) (eg : S.P i e g m)
    (ac : S.P i a c r) (bl : S.P i b l h) (rh : S.P j r h t)
    (x : A.X a) (y : A.X b) (z : A.X c) (w : A.X l) :
    HEq (A.op eg (A.op ab x y) (A.op cl z w)) (A.op rh (A.op ac x z) (A.op bl y w)) := by
  obtain ⟨k,st,ts⟩ := S.rect ij ab cl ac bl
  cases S.unique st eg
  cases S.unique ts rh
  exact heq_of_eq (A.laws.2 ij ab cl eg ac bl rh x y z w)

/-- A family of nerves on the positive site with strictly commuting products. -/
structure System (S : Signature B d directions) (W : Wide J) where
  atShape : J.Obj → Layer S
  pull : ∀ {x y} (g : J.hom x y), W.has g → Step (FaceMap.ident S) (atShape y) (atShape x)
  unit : ∀ {x a} (v : (atShape x).X a), (pull _ (W.unit x)).val a v = v
  comp : ∀ {x y z a} (g : J.hom x y) (h : J.hom y z) (p : W.has g) (q : W.has h)
    (v : (atShape z).X a), (pull g p).val a ((pull h q).val a v) =
      (pull (J.mul g h) (W.comp p q)).val a v

def constant (A : Layer S) (W : Wide J) : System S W :=
  ⟨fun _ => A,fun _ _ => Step.ident _,fun _ => rfl,fun _ _ _ _ _ => rfl⟩

variable {N : System S W} {M : System T W}
def System.space (N : System S W) (a : B) : Space W where
  obj x := Pasting.discrete ((N.atShape x).X a)
  act g p := ⟨(N.pull g p).val a,fun _ _ => rfl⟩
  ident t := N.unit t
  comp g h p q t := N.comp g h p q t

structure Map (f : FaceMap S T) (N : System S W) (M : System T W) where
  atShape : ∀ x, Step f (N.atShape x) (M.atShape x)
  natural : ∀ {x y a} (g : J.hom x y) (p : W.has g) (v : (N.atShape y).X a),
    (atShape x).val a ((N.pull g p).val a v) = (M.pull g p).val (f.map a) ((atShape y).val a v)

def Map.mor (u : Map f N M) (a : B) : Mor (N.space a) (M.space (f.map a)) where
  val x := ⟨(u.atShape x).val a,fun _ _ => rfl⟩
  natural g p v := u.natural g p v

def constMap (u : Step f A A') (W : Wide J) : Map f (constant A W) (constant A' W) :=
  ⟨fun _ => u,fun _ _ _ => rfl⟩

end Native
end
end WeakUnits.Cells
