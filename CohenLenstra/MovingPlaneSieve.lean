module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.MovingPlaneSieve

/-- Polynomials use increasing coefficient order. Normalization retains the zero polynomial as []. -/
def trim (f : List Nat) : List Nat := (f.reverse.dropWhile (· == 0)).reverse

/-- Cancel the top term without taking a modular inverse. Both inputs are normalized. -/
def cancel (p : Nat) (a b : List Nat) : List Nat :=
  let c := a.getLastD 0
  let d := b.getLastD 0
  let shift := List.replicate (a.length-b.length) 0 ++ b
  trim (List.zipWith (fun x y => (x*d+p*p-y*c)%p) a shift)

/-- Bounded Euclidean algorithm. Only termination with a nonzero constant certifies coprimality. -/
def affineCoprime (p : Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | fuel+1, a, b =>
      if b.isEmpty then a.length == 1
      else if a.length < b.length then affineCoprime p fuel b a
      else affineCoprime p fuel (cancel p a b) b

def projectiveCoprime (p : Nat) (a b : List Nat) : Bool :=
  (a.getLastD 0 != 0 || b.getLastD 0 != 0) && affineCoprime p 40 (trim a) (trim b)

def directions (p : Nat) : List (Nat × Nat) := (List.range p).map (fun i => (1,i)) ++ [(0,1)]

def atDirection (p : Nat) (rows : List (List Nat)) (d : Nat × Nat) : List Nat :=
  (List.range (rows.headD []).length).map fun j =>
    (List.range rows.length).foldl (fun total i =>
      (total + (rows[i]?.getD [])[j]?.getD 0 * d.1^(rows.length-1-i) * d.2^i)%p) 0

def fixedSeven : List (List Nat) := [[1, 0, 4, 0, 4], [1, 0, 0, 0, 4], [1, 0, 3, 0, 4, 0, 5, 0, 2]]
def normsMinusSeven : List (List Nat) := [[3, 0, 4, 0, 6], [0, 1, 0, 6, 0], [2, 0, 4, 0, 2]]
def normsPlusSeven : List (List Nat) := [[6, 0, 2, 0, 6], [0, 5, 0, 1, 0], [2, 0, 2, 0, 4]]
def normsMinusNineteen : List (List Nat) := [[11, 0, 3, 0, 11], [0, 16, 0, 11, 0], [6, 0, 9, 0, 11]]
def coordsMinusNineteen : List (List Nat) := [[0, 6, 0], [3, 0, 16], [0, 17, 0], [15, 0, 1]]
def normsPlusNineteen : List (List Nat) := [[6, 0, 13, 0, 11], [0, 18, 0, 18, 0], [6, 0, 1, 0, 6]]
def coordsPlusNineteen : List (List Nat) := [[0, 13, 0], [1, 0, 10], [0, 2, 0], [6, 0, 12]]

def sevenTest : Bool :=
  [normsMinusSeven,normsPlusSeven].all fun m =>
    (directions 7).all fun d => fixedSeven.all (projectiveCoprime 7 (atDirection 7 m d))

def nineteenData (n y : List (List Nat)) : List (List Nat × List Nat) :=
  (directions 19).map fun d => (atDirection 19 n d, atDirection 19 y d)

def nineteenTest : Bool :=
  let plus := nineteenData normsPlusNineteen coordsPlusNineteen
  (nineteenData normsMinusNineteen coordsMinusNineteen).all fun a =>
    plus.all fun b => projectiveCoprime 19 a.2 b.2 || projectiveCoprime 19 a.1 b.1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem seven_certificate : sevenTest = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem nineteen_certificate : nineteenTest = true := by decide +kernel

end Syxtek.CohenLenstra.MovingPlaneSieve

#print axioms Syxtek.CohenLenstra.MovingPlaneSieve.seven_certificate
#print axioms Syxtek.CohenLenstra.MovingPlaneSieve.nineteen_certificate
