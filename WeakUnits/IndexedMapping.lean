module
public import WeakUnits.IndexedLifting
public import WeakUnits.FillerFrames

@[expose] public section

/-! # The strict natural transformation space and its restrictions -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}

variable {L M N : Source J C} {T R S : Target J C} {K : Simp} {U V : Sub K}

structure Section (M : Source J C) (T : Target J C) (n : Nat) where
  val : ∀ a, (labels (M.obj a) (T.obj a)).obj n
  natural : ∀ {a b x} (i : J.Hom a b) (s : (M.obj b).obj x),
    (val a).app ((M.res i).app s) = ((T.res i).val x).app ((val b).app s)

theorem Section.ext {d e : Section M T n} (k : ∀ a, d.val a = e.val a) : d = e := by
  cases d
  cases e
  cases funext k
  rfl

def maps (M : Source J C) (T : Target J C) : Simp where
  obj := Section M T
  act u t :=
    ⟨fun a => (labels (M.obj a) (T.obj a)).act u (t.val a),fun i s =>
      (congrArg ((T.obj _).obj _ |>.act u) (t.natural i s)).trans
        (((T.res i).val _).natural u _).symm⟩
  ident t := Section.ext fun a => (labels (M.obj a) (T.obj a)).ident (t.val a)
  comp u v t := Section.ext fun a => (labels (M.obj a) (T.obj a)).comp u v (t.val a)

def project (i : SourceMap L M) (T : Target J C) : Map (maps M T) (maps L T) where
  app t := ⟨fun a => (i.val a).seq (t.val a),fun f s =>
    (congrArg (t.val _).app (i.natural f s)).trans (t.natural f _)⟩
  natural _ _ := rfl

def cross (M : Source J C) (T : Target J C) (j : J.Hom a b) :
    Map (maps M T) (labels (M.obj b) (T.obj a)) where
  app {n} t := (t.val b).seq ((T.res j).level n)
  natural v _ := Site.NatMap.ext fun _ => ((T.res j).val _).natural v _

theorem commute (i : SourceMap L M) (T : Target J C) (j : J.Hom a b) :
    (cross M T j).thenMap (along (i.val b) (T.obj a)) =
      (project i T).thenMap (cross L T j) := rfl

namespace Family

def unpack (t : PartialMap U (maps M T)) : Family M T U where
  val a := ⟨fun s h => (t.val s h).val a,
    fun v s h => congrArg (fun d => Section.val d a) (t.natural v s h)⟩
  natural i s h := (t.val s h).natural i

def pack (t : Family M T U) : PartialMap U (maps M T) where
  val s h := ⟨fun a => (t.val a).val s h,fun i => t.natural i s h⟩
  natural v s h := Section.ext fun a => (t.val a).natural v s h

theorem pack_unpack (t : PartialMap U (maps M T)) : (unpack t).pack = t := rfl
theorem unpack_pack (t : Family M T U) : unpack t.pack = t := rfl

theorem across_unpacked (t : PartialMap U (maps M T)) (j : J.Hom a b) :
    (unpack t).across j = t.post (cross M T j) := rfl

end Family
end WeakUnits.Theta.Indexed
