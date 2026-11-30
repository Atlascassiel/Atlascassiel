import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic

/-! # The class-two product and the lift of a quotient

In an odd-order group the central term is half the alternating pairing.
The formulas below use the halved pairing as an input. An equivariant
homomorphism must send each inverted generator to a pure lift.
-/

namespace Syxtek.CohenLenstra

section

variable {A W : Type*} [AddCommGroup A] [AddCommGroup W]

def classTwoProduct (b : A →+ (A →+ W)) (x y : A × W) : A × W :=
  (x.1 + y.1, x.2 + y.2 + b x.1 y.1)

def classTwoReflection (x : A × W) : A × W := (-x.1, x.2)

theorem classTwo_assoc (b : A →+ (A →+ W)) (x y z : A × W) :
    classTwoProduct b (classTwoProduct b x y) z =
      classTwoProduct b x (classTwoProduct b y z) := by
  ext <;> simp [classTwoProduct, map_add, add_assoc]
  abel

theorem classTwo_inverse (b : A →+ (A →+ W)) (alt : ∀ a, b a a = 0)
    (x : A × W) : classTwoProduct b x (-x.1, -x.2) = (0,0) := by
  ext <;> simp [classTwoProduct, map_neg, alt]

theorem classTwo_reflect (b : A →+ (A →+ W)) (x y : A × W) :
    classTwoReflection (classTwoProduct b x y) =
      classTwoProduct b (classTwoReflection x) (classTwoReflection y) := by
  ext <;> simp [classTwoReflection, classTwoProduct, map_neg, add_comm]

theorem classTwo_inverted_lifts (odd : ∀ w : W, w = -w → w = 0) (x : A × W)
    (inverted : classTwoReflection x = (-x.1, -x.2)) : x.2 = 0 :=
  odd x.2 (congrArg Prod.snd inverted)

variable {B U : Type*} [AddCommGroup B] [AddCommGroup U]

theorem classTwo_quotient (b : A →+ (A →+ W)) (c : B →+ (B →+ U))
    (f : A →+ B) (g : W →+ U) (bracket : ∀ a a', g (b a a') = c (f a) (f a'))
    (x y : A × W) :
    Prod.map f g (classTwoProduct b x y) =
      classTwoProduct c (Prod.map f g x) (Prod.map f g y) := by
  ext <;> simp [classTwoProduct, map_add, bracket]

theorem classTwo_lift_unique (b : A →+ (A →+ W)) (c : B →+ (B →+ U))
    (odd : ∀ u : U, u = -u → u = 0) (h : A × W → B × U)
    (mul : ∀ x y, h (classTwoProduct b x y) = classTwoProduct c (h x) (h y))
    (f : A → B) (g : W → U) (first : ∀ a, (h (a,0)).1 = f a)
    (inverted : ∀ a, classTwoReflection (h (a,0)) = (-(h (a,0)).1, -(h (a,0)).2))
    (central : ∀ w, h (0,w) = (0,g w)) (x : A × W) : h x = (f x.1, g x.2) := by
  have pure (a : A) : h (a,0) = (f a,0) :=
    Prod.ext (first a) (classTwo_inverted_lifts odd _ (inverted a))
  have split : x = classTwoProduct b (x.1,0) (0,x.2) := by
    ext <;> simp [classTwoProduct]
  calc
    h x = h (classTwoProduct b (x.1,0) (0,x.2)) := congrArg h split
    _ = classTwoProduct c (h (x.1,0)) (h (0,x.2)) := mul _ _
    _ = (f x.1, g x.2) := by rw [pure,central]; simp [classTwoProduct]

end

end Syxtek.CohenLenstra
