import Brent.LWH.Kernel
import Brent.PointTangents

/-!
# The 146 orbit generators at the Li–Wang–Hu point span 143 dimensions

The generators are the 48 matrix units of the three global `GL₄` factors and the 98 term
scalings (compensated in the second input or in the output), indexed as follows:

* `n < 48`: the matrix unit `(g, i, j) = (n / 16, (n % 16) / 4, n % 4)` in vertex `g`;
* `n ≥ 48`: the scaling of summand `(n - 48) / 2`, compensated in the second input if
  `n - 48` is odd and in the output if it is even.

Each generator is the tangent of an exact dual-number family through the point (a change of
basis or a rescaling), so it lies in the kernel of the Jacobian over every field. A `143 × 143`
minor is upper triangular with diagonal `±1` (kernel-checked), so 143 of them are independent
over every field. The three remaining generators, the identity units `(g, 0, 0)`, are integer
combinations of the kept ones (the central scalings), so the span has dimension exactly 143.
-/

open scoped BigOperators Matrix

namespace Brent.LWH

/-- Vertex number `n` (row-major in the `4 × 4` matrix). -/
def vtx (n : Nat) : SquareVertex := finProdFinEquiv.symm (Fin.ofNat 4 n)

/-- Summand number `n`. -/
def summ (n : Nat) : SquareSummand := finProdFinEquiv.symm (Fin.ofNat 49 n)

/-- Coordinates of orbit generator `n` at a decomposition `d`. -/
def orbitCoord {R : Type} [CommRing R] (d : Decomposition R SquareVertex SquareSummand)
    (n : Fin 146) : Variable SquareVertex SquareSummand → R
  | (s, m, (a, b)) =>
    if n.val < 48 then
      d.vertexUnitCoefficient (Fin.ofNat 3 (n.val / 16)) (vtx (n.val % 16 / 4)) (vtx (n.val % 4)) s m a b
    else
      FamilyParameters.termUnitCoefficient d (summ ((n.val - 48) / 2)) ((n.val - 48) % 2 == 1) s m a b

theorem orbitCoord_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (d : Decomposition R SquareVertex SquareSummand) (n : Fin 146)
    (x : Variable SquareVertex SquareSummand) :
    orbitCoord (d.map f) n x = f (orbitCoord d n x) := by
  obtain ⟨s, m, a, b⟩ := x
  simp only [orbitCoord]
  split_ifs
  · exact Decomposition.vertexUnitCoefficient_map f d _ _ _ s m a b
  · exact FamilyParameters.termUnitCoefficient_map f d _ _ s m a b

section Field

variable (K : Type) [Field K]

/-- The orbit generators at the point over `K`. -/
noncomputable def orbitGens (n : Fin 146) : Variable SquareVertex SquareSummand → K :=
  orbitCoord (pointK K) n

theorem orbitGens_cast (n : Fin 146) (x : Variable SquareVertex SquareSummand) :
    orbitGens K n x = ((orbitCoord pointDec n x : ℤ) : K) :=
  orbitCoord_map (Int.castRingHom K) pointDec n x

/-! ### Every generator is tangent -/

/-- Matrix–vector form of `tangent_satisfies_differential`. -/
theorem mulVec_tangent {q : Decomposition K SquareVertex SquareSummand}
    (D : Decomposition (DualNumber K) SquareVertex SquareSummand) (hD : D.Solves)
    (hc : D.constantPart = q) (v : Variable SquareVertex SquareSummand → K)
    (hv : ∀ x, D.tangentPart.coordinates x = v x) :
    (Matrix.of fun (e : EquationIndex SquareVertex) (x : Variable SquareVertex SquareSummand) =>
      q.jacobianColumn x e.1 e.2.1 e.2.2) *ᵥ v = 0 := by
  funext e
  have h0 := Decomposition.tangent_satisfies_differential D hD e.1 e.2.1 e.2.2
  rw [hc, Decomposition.jacobianEntry_eq_sum] at h0
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← h0]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hv, mul_comm]

theorem map_constant_forget (d : Decomposition K SquareVertex SquareSummand) :
    (d.map (Jets.constant K)).map (Jets.forget K) = d := by
  cases d
  rfl

/-- The dual-number family of a global matrix-unit generator. -/
noncomputable def vertexJet (g : Fin 3) (i j : SquareVertex) :
    Decomposition (DualNumber K) SquareVertex SquareSummand :=
  ((pointK K).map (Jets.constant K)).changeBasis
    (matrixJet (Decomposition.vertexUnit g 0 i j)) (matrixJet (Decomposition.vertexUnit g 1 i j))
    (matrixJet (Decomposition.vertexUnit g 2 i j))

/-- The dual-number family of a term scaling. -/
noncomputable def termJet (k : SquareSummand) (second : Bool) :
    Decomposition (DualNumber K) SquareVertex SquareSummand :=
  ((pointK K).map (Jets.constant K)).rescale (fun s => Jets.scalarJet (if s = k then 1 else 0))
    (fun s => Jets.scalarJet (if s = k then (if second then -1 else 0) else 0))

variable {K}

theorem vertexJet_solves (hq : pointDec.Solves) (g : Fin 3) (i j : SquareVertex) :
    (vertexJet K g i j).Solves :=
  Decomposition.solves_changeBasis
    (Decomposition.solves_map _ (Decomposition.solves_map _ hq)) _ _ _

theorem termJet_solves (hq : pointDec.Solves) (k : SquareSummand) (second : Bool) :
    (termJet K k second).Solves :=
  Decomposition.solves_rescale (Decomposition.solves_map _ (Decomposition.solves_map _ hq)) _ _

theorem vertexJet_constant (g : Fin 3) (i j : SquareVertex) :
    (vertexJet K g i j).constantPart = pointK K := by
  change (vertexJet K g i j).map (Jets.forget K) = pointK K
  rw [vertexJet, Decomposition.map_changeBasis]
  simp only [Jets.forget_matrixJet, map_constant_forget, Decomposition.changeBasis_identity]

theorem termJet_constant (k : SquareSummand) (second : Bool) :
    (termJet K k second).constantPart = pointK K := by
  change (termJet K k second).map (Jets.forget K) = pointK K
  rw [termJet, Decomposition.map_rescale]
  simp only [Jets.forget_scalarJet, map_constant_forget, FamilyParameters.rescale_identity]

theorem vertexJet_tangent (g : Fin 3) (i j : SquareVertex) (s : SquareSummand) (m : Mode)
    (a b : SquareVertex) :
    (vertexJet K g i j).tangentPart.coordinates (s, m, (a, b)) =
      (pointK K).vertexUnitCoefficient g i j s m a b := by
  rw [vertexJet, Decomposition.tangent_changeBasis, Decomposition.vertexVariation_unit]

theorem termJet_tangent (k : SquareSummand) (second : Bool) (s : SquareSummand) (m : Mode)
    (a b : SquareVertex) :
    (termJet K k second).tangentPart.coordinates (s, m, (a, b)) =
      FamilyParameters.termUnitCoefficient (pointK K) k second s m a b := by
  cases second <;> cases m <;> by_cases hk : s = k <;>
    simp [termJet, FamilyParameters.termUnitCoefficient, Decomposition.coordinates,
      Decomposition.rescale, Decomposition.tangentPart, Jets.scalarJet, Decomposition.map,
      Jets.constant, hk]

variable (K)

/-- **Every orbit generator lies in the kernel of the Jacobian**, over every field. -/
theorem orbitGens_tangent (hq : pointDec.Solves) (n : Fin 146) : jacK K *ᵥ orbitGens K n = 0 := by
  by_cases hn : n.val < 48
  · refine mulVec_tangent K
      (vertexJet K (Fin.ofNat 3 (n.val / 16)) (vtx (n.val % 16 / 4)) (vtx (n.val % 4)))
      (vertexJet_solves hq _ _ _) (vertexJet_constant _ _ _) _ ?_
    rintro ⟨s, m, a, b⟩
    rw [vertexJet_tangent]
    simp only [orbitGens, orbitCoord, if_pos hn]
  · refine mulVec_tangent K
      (termJet K (summ ((n.val - 48) / 2)) ((n.val - 48) % 2 == 1))
      (termJet_solves hq _ _) (termJet_constant _ _) _ ?_
    rintro ⟨s, m, a, b⟩
    rw [termJet_tangent]
    simp only [orbitGens, orbitCoord, if_neg hn]

end Field

/-! ### 143 independent generators -/

/-- The integer orbit minor on the chosen coordinates. -/
def orbitMinor : Matrix (Fin 143) (Fin 143) ℤ :=
  Matrix.of fun i j => orbitCoord pointDec (kept i) (squareVariableNumber.symm (orbitCoordNum j))

-- Fast indexed copies of the two literal vectors. The kernel proves their
-- equality to the original data before any minor is checked.
private def orbitKeptFast (i : Fin 143) : Fin 146 :=
  (#[1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20,
    22, 23, 24, 25, 27, 28, 29, 30, 33, 34, 35, 36, 38, 39, 40, 41,
    43, 44, 45, 46, 60, 37, 42, 47, 61, 5, 10, 15, 21, 26, 31, 48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 65, 66,
    67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82,
    83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98,
    99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114,
    115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
    131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] : Array (Fin 146))[i.val]!

private def orbitCoordNumFast (i : Fin 143) : Fin 2352 :=
  (#[274, 34, 560, 194, 133, 206, 1, 5, 13, 332, 286, 46, 152, 8, 576, 258,
    53, 270, 17, 21, 29, 291, 155, 11, 216, 24, 496, 184, 69, 187, 36, 37,
    39, 307, 219, 27, 320, 321, 322, 323, 288, 292, 296, 300, 308, 312, 316, 38,
    9, 86, 54, 137, 102, 185, 153, 229, 198, 278, 245, 373, 341, 416, 384, 464,
    432, 512, 484, 572, 528, 609, 579, 656, 624, 704, 672, 756, 720, 800, 772, 855,
    829, 897, 865, 944, 912, 992, 960, 1040, 1008, 1091, 1057, 1136, 1116, 1184, 1159, 1233,
    1208, 1280, 1255, 1335, 1303, 1376, 1352, 1424, 1399, 1476, 1444, 1533, 1495, 1569, 1537, 1629,
    1586, 1665, 1634, 1714, 1681, 1762, 1730, 1808, 1776, 1864, 1824, 1908, 1872, 1956, 1920, 2004,
    1968, 2059, 2017, 2100, 2068, 2149, 2116, 2194, 2173, 2247, 2213, 2301, 2269, 2340, 2304] : Array (Fin 2352))[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitKeptFast_eq : ∀ i : Fin 143, orbitKeptFast i = kept i := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitCoordNumFast_eq : ∀ i : Fin 143, orbitCoordNumFast i = orbitCoordNum i := by
  decide +kernel

private def orbitMinorFast (i j : Fin 143) : ℤ :=
  orbitCoord pointDec (orbitKeptFast i) (squareVariableNumber.symm (orbitCoordNumFast j))

private theorem orbitMinorFast_eq (i j : Fin 143) :
    orbitMinorFast i j = orbitMinor i j := by
  simp only [orbitMinorFast, orbitMinor, Matrix.of_apply, orbitKeptFast_eq, orbitCoordNumFast_eq]

-- Each certificate enumerates only the entries strictly below the diagonal.
-- Separate declarations keep kernel reductions bounded and reusable.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow001 : ∀ j : Fin 1,
    orbitMinorFast 1 (Fin.castLE (by decide : 1 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow002 : ∀ j : Fin 2,
    orbitMinorFast 2 (Fin.castLE (by decide : 2 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow003 : ∀ j : Fin 3,
    orbitMinorFast 3 (Fin.castLE (by decide : 3 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow004 : ∀ j : Fin 4,
    orbitMinorFast 4 (Fin.castLE (by decide : 4 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow005 : ∀ j : Fin 5,
    orbitMinorFast 5 (Fin.castLE (by decide : 5 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow006 : ∀ j : Fin 6,
    orbitMinorFast 6 (Fin.castLE (by decide : 6 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow007 : ∀ j : Fin 7,
    orbitMinorFast 7 (Fin.castLE (by decide : 7 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow008 : ∀ j : Fin 8,
    orbitMinorFast 8 (Fin.castLE (by decide : 8 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow009 : ∀ j : Fin 9,
    orbitMinorFast 9 (Fin.castLE (by decide : 9 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow010 : ∀ j : Fin 10,
    orbitMinorFast 10 (Fin.castLE (by decide : 10 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow011 : ∀ j : Fin 11,
    orbitMinorFast 11 (Fin.castLE (by decide : 11 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow012 : ∀ j : Fin 12,
    orbitMinorFast 12 (Fin.castLE (by decide : 12 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow013 : ∀ j : Fin 13,
    orbitMinorFast 13 (Fin.castLE (by decide : 13 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow014 : ∀ j : Fin 14,
    orbitMinorFast 14 (Fin.castLE (by decide : 14 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow015 : ∀ j : Fin 15,
    orbitMinorFast 15 (Fin.castLE (by decide : 15 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow016 : ∀ j : Fin 16,
    orbitMinorFast 16 (Fin.castLE (by decide : 16 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow017 : ∀ j : Fin 17,
    orbitMinorFast 17 (Fin.castLE (by decide : 17 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow018 : ∀ j : Fin 18,
    orbitMinorFast 18 (Fin.castLE (by decide : 18 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow019 : ∀ j : Fin 19,
    orbitMinorFast 19 (Fin.castLE (by decide : 19 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow020 : ∀ j : Fin 20,
    orbitMinorFast 20 (Fin.castLE (by decide : 20 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow021 : ∀ j : Fin 21,
    orbitMinorFast 21 (Fin.castLE (by decide : 21 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow022 : ∀ j : Fin 22,
    orbitMinorFast 22 (Fin.castLE (by decide : 22 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow023 : ∀ j : Fin 23,
    orbitMinorFast 23 (Fin.castLE (by decide : 23 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow024 : ∀ j : Fin 24,
    orbitMinorFast 24 (Fin.castLE (by decide : 24 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow025 : ∀ j : Fin 25,
    orbitMinorFast 25 (Fin.castLE (by decide : 25 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow026 : ∀ j : Fin 26,
    orbitMinorFast 26 (Fin.castLE (by decide : 26 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow027 : ∀ j : Fin 27,
    orbitMinorFast 27 (Fin.castLE (by decide : 27 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow028 : ∀ j : Fin 28,
    orbitMinorFast 28 (Fin.castLE (by decide : 28 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow029 : ∀ j : Fin 29,
    orbitMinorFast 29 (Fin.castLE (by decide : 29 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow030 : ∀ j : Fin 30,
    orbitMinorFast 30 (Fin.castLE (by decide : 30 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow031 : ∀ j : Fin 31,
    orbitMinorFast 31 (Fin.castLE (by decide : 31 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow032 : ∀ j : Fin 32,
    orbitMinorFast 32 (Fin.castLE (by decide : 32 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow033 : ∀ j : Fin 33,
    orbitMinorFast 33 (Fin.castLE (by decide : 33 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow034 : ∀ j : Fin 34,
    orbitMinorFast 34 (Fin.castLE (by decide : 34 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow035 : ∀ j : Fin 35,
    orbitMinorFast 35 (Fin.castLE (by decide : 35 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow036 : ∀ j : Fin 36,
    orbitMinorFast 36 (Fin.castLE (by decide : 36 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow037 : ∀ j : Fin 37,
    orbitMinorFast 37 (Fin.castLE (by decide : 37 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow038 : ∀ j : Fin 38,
    orbitMinorFast 38 (Fin.castLE (by decide : 38 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow039 : ∀ j : Fin 39,
    orbitMinorFast 39 (Fin.castLE (by decide : 39 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow040 : ∀ j : Fin 40,
    orbitMinorFast 40 (Fin.castLE (by decide : 40 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow041 : ∀ j : Fin 41,
    orbitMinorFast 41 (Fin.castLE (by decide : 41 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow042 : ∀ j : Fin 42,
    orbitMinorFast 42 (Fin.castLE (by decide : 42 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow043 : ∀ j : Fin 43,
    orbitMinorFast 43 (Fin.castLE (by decide : 43 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow044 : ∀ j : Fin 44,
    orbitMinorFast 44 (Fin.castLE (by decide : 44 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow045 : ∀ j : Fin 45,
    orbitMinorFast 45 (Fin.castLE (by decide : 45 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow046 : ∀ j : Fin 46,
    orbitMinorFast 46 (Fin.castLE (by decide : 46 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow047 : ∀ j : Fin 47,
    orbitMinorFast 47 (Fin.castLE (by decide : 47 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow048 : ∀ j : Fin 48,
    orbitMinorFast 48 (Fin.castLE (by decide : 48 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow049 : ∀ j : Fin 49,
    orbitMinorFast 49 (Fin.castLE (by decide : 49 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow050 : ∀ j : Fin 50,
    orbitMinorFast 50 (Fin.castLE (by decide : 50 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow051 : ∀ j : Fin 51,
    orbitMinorFast 51 (Fin.castLE (by decide : 51 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow052 : ∀ j : Fin 52,
    orbitMinorFast 52 (Fin.castLE (by decide : 52 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow053 : ∀ j : Fin 53,
    orbitMinorFast 53 (Fin.castLE (by decide : 53 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow054 : ∀ j : Fin 54,
    orbitMinorFast 54 (Fin.castLE (by decide : 54 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow055 : ∀ j : Fin 55,
    orbitMinorFast 55 (Fin.castLE (by decide : 55 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow056 : ∀ j : Fin 56,
    orbitMinorFast 56 (Fin.castLE (by decide : 56 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow057 : ∀ j : Fin 57,
    orbitMinorFast 57 (Fin.castLE (by decide : 57 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow058 : ∀ j : Fin 58,
    orbitMinorFast 58 (Fin.castLE (by decide : 58 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow059 : ∀ j : Fin 59,
    orbitMinorFast 59 (Fin.castLE (by decide : 59 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow060 : ∀ j : Fin 60,
    orbitMinorFast 60 (Fin.castLE (by decide : 60 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow061 : ∀ j : Fin 61,
    orbitMinorFast 61 (Fin.castLE (by decide : 61 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow062 : ∀ j : Fin 62,
    orbitMinorFast 62 (Fin.castLE (by decide : 62 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow063 : ∀ j : Fin 63,
    orbitMinorFast 63 (Fin.castLE (by decide : 63 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow064 : ∀ j : Fin 64,
    orbitMinorFast 64 (Fin.castLE (by decide : 64 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow065 : ∀ j : Fin 65,
    orbitMinorFast 65 (Fin.castLE (by decide : 65 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow066 : ∀ j : Fin 66,
    orbitMinorFast 66 (Fin.castLE (by decide : 66 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow067 : ∀ j : Fin 67,
    orbitMinorFast 67 (Fin.castLE (by decide : 67 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow068 : ∀ j : Fin 68,
    orbitMinorFast 68 (Fin.castLE (by decide : 68 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow069 : ∀ j : Fin 69,
    orbitMinorFast 69 (Fin.castLE (by decide : 69 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow070 : ∀ j : Fin 70,
    orbitMinorFast 70 (Fin.castLE (by decide : 70 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow071 : ∀ j : Fin 71,
    orbitMinorFast 71 (Fin.castLE (by decide : 71 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow072 : ∀ j : Fin 72,
    orbitMinorFast 72 (Fin.castLE (by decide : 72 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow073 : ∀ j : Fin 73,
    orbitMinorFast 73 (Fin.castLE (by decide : 73 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow074 : ∀ j : Fin 74,
    orbitMinorFast 74 (Fin.castLE (by decide : 74 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow075 : ∀ j : Fin 75,
    orbitMinorFast 75 (Fin.castLE (by decide : 75 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow076 : ∀ j : Fin 76,
    orbitMinorFast 76 (Fin.castLE (by decide : 76 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow077 : ∀ j : Fin 77,
    orbitMinorFast 77 (Fin.castLE (by decide : 77 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow078 : ∀ j : Fin 78,
    orbitMinorFast 78 (Fin.castLE (by decide : 78 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow079 : ∀ j : Fin 79,
    orbitMinorFast 79 (Fin.castLE (by decide : 79 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow080 : ∀ j : Fin 80,
    orbitMinorFast 80 (Fin.castLE (by decide : 80 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow081 : ∀ j : Fin 81,
    orbitMinorFast 81 (Fin.castLE (by decide : 81 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow082 : ∀ j : Fin 82,
    orbitMinorFast 82 (Fin.castLE (by decide : 82 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow083 : ∀ j : Fin 83,
    orbitMinorFast 83 (Fin.castLE (by decide : 83 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow084 : ∀ j : Fin 84,
    orbitMinorFast 84 (Fin.castLE (by decide : 84 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow085 : ∀ j : Fin 85,
    orbitMinorFast 85 (Fin.castLE (by decide : 85 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow086 : ∀ j : Fin 86,
    orbitMinorFast 86 (Fin.castLE (by decide : 86 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow087 : ∀ j : Fin 87,
    orbitMinorFast 87 (Fin.castLE (by decide : 87 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow088 : ∀ j : Fin 88,
    orbitMinorFast 88 (Fin.castLE (by decide : 88 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow089 : ∀ j : Fin 89,
    orbitMinorFast 89 (Fin.castLE (by decide : 89 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow090 : ∀ j : Fin 90,
    orbitMinorFast 90 (Fin.castLE (by decide : 90 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow091 : ∀ j : Fin 91,
    orbitMinorFast 91 (Fin.castLE (by decide : 91 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow092 : ∀ j : Fin 92,
    orbitMinorFast 92 (Fin.castLE (by decide : 92 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow093 : ∀ j : Fin 93,
    orbitMinorFast 93 (Fin.castLE (by decide : 93 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow094 : ∀ j : Fin 94,
    orbitMinorFast 94 (Fin.castLE (by decide : 94 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow095 : ∀ j : Fin 95,
    orbitMinorFast 95 (Fin.castLE (by decide : 95 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow096 : ∀ j : Fin 96,
    orbitMinorFast 96 (Fin.castLE (by decide : 96 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow097 : ∀ j : Fin 97,
    orbitMinorFast 97 (Fin.castLE (by decide : 97 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow098 : ∀ j : Fin 98,
    orbitMinorFast 98 (Fin.castLE (by decide : 98 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow099 : ∀ j : Fin 99,
    orbitMinorFast 99 (Fin.castLE (by decide : 99 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow100 : ∀ j : Fin 100,
    orbitMinorFast 100 (Fin.castLE (by decide : 100 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow101 : ∀ j : Fin 101,
    orbitMinorFast 101 (Fin.castLE (by decide : 101 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow102 : ∀ j : Fin 102,
    orbitMinorFast 102 (Fin.castLE (by decide : 102 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow103 : ∀ j : Fin 103,
    orbitMinorFast 103 (Fin.castLE (by decide : 103 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow104 : ∀ j : Fin 104,
    orbitMinorFast 104 (Fin.castLE (by decide : 104 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow105 : ∀ j : Fin 105,
    orbitMinorFast 105 (Fin.castLE (by decide : 105 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow106 : ∀ j : Fin 106,
    orbitMinorFast 106 (Fin.castLE (by decide : 106 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow107 : ∀ j : Fin 107,
    orbitMinorFast 107 (Fin.castLE (by decide : 107 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow108 : ∀ j : Fin 108,
    orbitMinorFast 108 (Fin.castLE (by decide : 108 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow109 : ∀ j : Fin 109,
    orbitMinorFast 109 (Fin.castLE (by decide : 109 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow110 : ∀ j : Fin 110,
    orbitMinorFast 110 (Fin.castLE (by decide : 110 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow111 : ∀ j : Fin 111,
    orbitMinorFast 111 (Fin.castLE (by decide : 111 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow112 : ∀ j : Fin 112,
    orbitMinorFast 112 (Fin.castLE (by decide : 112 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow113 : ∀ j : Fin 113,
    orbitMinorFast 113 (Fin.castLE (by decide : 113 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow114 : ∀ j : Fin 114,
    orbitMinorFast 114 (Fin.castLE (by decide : 114 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow115 : ∀ j : Fin 115,
    orbitMinorFast 115 (Fin.castLE (by decide : 115 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow116 : ∀ j : Fin 116,
    orbitMinorFast 116 (Fin.castLE (by decide : 116 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow117 : ∀ j : Fin 117,
    orbitMinorFast 117 (Fin.castLE (by decide : 117 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow118 : ∀ j : Fin 118,
    orbitMinorFast 118 (Fin.castLE (by decide : 118 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow119 : ∀ j : Fin 119,
    orbitMinorFast 119 (Fin.castLE (by decide : 119 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow120 : ∀ j : Fin 120,
    orbitMinorFast 120 (Fin.castLE (by decide : 120 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow121 : ∀ j : Fin 121,
    orbitMinorFast 121 (Fin.castLE (by decide : 121 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow122 : ∀ j : Fin 122,
    orbitMinorFast 122 (Fin.castLE (by decide : 122 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow123 : ∀ j : Fin 123,
    orbitMinorFast 123 (Fin.castLE (by decide : 123 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow124 : ∀ j : Fin 124,
    orbitMinorFast 124 (Fin.castLE (by decide : 124 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow125 : ∀ j : Fin 125,
    orbitMinorFast 125 (Fin.castLE (by decide : 125 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow126 : ∀ j : Fin 126,
    orbitMinorFast 126 (Fin.castLE (by decide : 126 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow127 : ∀ j : Fin 127,
    orbitMinorFast 127 (Fin.castLE (by decide : 127 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow128 : ∀ j : Fin 128,
    orbitMinorFast 128 (Fin.castLE (by decide : 128 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow129 : ∀ j : Fin 129,
    orbitMinorFast 129 (Fin.castLE (by decide : 129 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow130 : ∀ j : Fin 130,
    orbitMinorFast 130 (Fin.castLE (by decide : 130 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow131 : ∀ j : Fin 131,
    orbitMinorFast 131 (Fin.castLE (by decide : 131 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow132 : ∀ j : Fin 132,
    orbitMinorFast 132 (Fin.castLE (by decide : 132 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow133 : ∀ j : Fin 133,
    orbitMinorFast 133 (Fin.castLE (by decide : 133 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow134 : ∀ j : Fin 134,
    orbitMinorFast 134 (Fin.castLE (by decide : 134 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow135 : ∀ j : Fin 135,
    orbitMinorFast 135 (Fin.castLE (by decide : 135 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow136 : ∀ j : Fin 136,
    orbitMinorFast 136 (Fin.castLE (by decide : 136 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow137 : ∀ j : Fin 137,
    orbitMinorFast 137 (Fin.castLE (by decide : 137 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow138 : ∀ j : Fin 138,
    orbitMinorFast 138 (Fin.castLE (by decide : 138 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow139 : ∀ j : Fin 139,
    orbitMinorFast 139 (Fin.castLE (by decide : 139 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow140 : ∀ j : Fin 140,
    orbitMinorFast 140 (Fin.castLE (by decide : 140 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow141 : ∀ j : Fin 141,
    orbitMinorFast 141 (Fin.castLE (by decide : 141 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitUpperRow142 : ∀ j : Fin 142,
    orbitMinorFast 142 (Fin.castLE (by decide : 142 ≤ 143) j) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbitMinor_upper : ∀ i j : Fin 143, j < i → orbitMinor i j = 0 := by
  intro i j hij
  rw [← orbitMinorFast_eq i j]
  fin_cases i
  · change j.val < 0 at hij
    omega
  · exact orbitUpperRow001 ⟨j.val, hij⟩
  · exact orbitUpperRow002 ⟨j.val, hij⟩
  · exact orbitUpperRow003 ⟨j.val, hij⟩
  · exact orbitUpperRow004 ⟨j.val, hij⟩
  · exact orbitUpperRow005 ⟨j.val, hij⟩
  · exact orbitUpperRow006 ⟨j.val, hij⟩
  · exact orbitUpperRow007 ⟨j.val, hij⟩
  · exact orbitUpperRow008 ⟨j.val, hij⟩
  · exact orbitUpperRow009 ⟨j.val, hij⟩
  · exact orbitUpperRow010 ⟨j.val, hij⟩
  · exact orbitUpperRow011 ⟨j.val, hij⟩
  · exact orbitUpperRow012 ⟨j.val, hij⟩
  · exact orbitUpperRow013 ⟨j.val, hij⟩
  · exact orbitUpperRow014 ⟨j.val, hij⟩
  · exact orbitUpperRow015 ⟨j.val, hij⟩
  · exact orbitUpperRow016 ⟨j.val, hij⟩
  · exact orbitUpperRow017 ⟨j.val, hij⟩
  · exact orbitUpperRow018 ⟨j.val, hij⟩
  · exact orbitUpperRow019 ⟨j.val, hij⟩
  · exact orbitUpperRow020 ⟨j.val, hij⟩
  · exact orbitUpperRow021 ⟨j.val, hij⟩
  · exact orbitUpperRow022 ⟨j.val, hij⟩
  · exact orbitUpperRow023 ⟨j.val, hij⟩
  · exact orbitUpperRow024 ⟨j.val, hij⟩
  · exact orbitUpperRow025 ⟨j.val, hij⟩
  · exact orbitUpperRow026 ⟨j.val, hij⟩
  · exact orbitUpperRow027 ⟨j.val, hij⟩
  · exact orbitUpperRow028 ⟨j.val, hij⟩
  · exact orbitUpperRow029 ⟨j.val, hij⟩
  · exact orbitUpperRow030 ⟨j.val, hij⟩
  · exact orbitUpperRow031 ⟨j.val, hij⟩
  · exact orbitUpperRow032 ⟨j.val, hij⟩
  · exact orbitUpperRow033 ⟨j.val, hij⟩
  · exact orbitUpperRow034 ⟨j.val, hij⟩
  · exact orbitUpperRow035 ⟨j.val, hij⟩
  · exact orbitUpperRow036 ⟨j.val, hij⟩
  · exact orbitUpperRow037 ⟨j.val, hij⟩
  · exact orbitUpperRow038 ⟨j.val, hij⟩
  · exact orbitUpperRow039 ⟨j.val, hij⟩
  · exact orbitUpperRow040 ⟨j.val, hij⟩
  · exact orbitUpperRow041 ⟨j.val, hij⟩
  · exact orbitUpperRow042 ⟨j.val, hij⟩
  · exact orbitUpperRow043 ⟨j.val, hij⟩
  · exact orbitUpperRow044 ⟨j.val, hij⟩
  · exact orbitUpperRow045 ⟨j.val, hij⟩
  · exact orbitUpperRow046 ⟨j.val, hij⟩
  · exact orbitUpperRow047 ⟨j.val, hij⟩
  · exact orbitUpperRow048 ⟨j.val, hij⟩
  · exact orbitUpperRow049 ⟨j.val, hij⟩
  · exact orbitUpperRow050 ⟨j.val, hij⟩
  · exact orbitUpperRow051 ⟨j.val, hij⟩
  · exact orbitUpperRow052 ⟨j.val, hij⟩
  · exact orbitUpperRow053 ⟨j.val, hij⟩
  · exact orbitUpperRow054 ⟨j.val, hij⟩
  · exact orbitUpperRow055 ⟨j.val, hij⟩
  · exact orbitUpperRow056 ⟨j.val, hij⟩
  · exact orbitUpperRow057 ⟨j.val, hij⟩
  · exact orbitUpperRow058 ⟨j.val, hij⟩
  · exact orbitUpperRow059 ⟨j.val, hij⟩
  · exact orbitUpperRow060 ⟨j.val, hij⟩
  · exact orbitUpperRow061 ⟨j.val, hij⟩
  · exact orbitUpperRow062 ⟨j.val, hij⟩
  · exact orbitUpperRow063 ⟨j.val, hij⟩
  · exact orbitUpperRow064 ⟨j.val, hij⟩
  · exact orbitUpperRow065 ⟨j.val, hij⟩
  · exact orbitUpperRow066 ⟨j.val, hij⟩
  · exact orbitUpperRow067 ⟨j.val, hij⟩
  · exact orbitUpperRow068 ⟨j.val, hij⟩
  · exact orbitUpperRow069 ⟨j.val, hij⟩
  · exact orbitUpperRow070 ⟨j.val, hij⟩
  · exact orbitUpperRow071 ⟨j.val, hij⟩
  · exact orbitUpperRow072 ⟨j.val, hij⟩
  · exact orbitUpperRow073 ⟨j.val, hij⟩
  · exact orbitUpperRow074 ⟨j.val, hij⟩
  · exact orbitUpperRow075 ⟨j.val, hij⟩
  · exact orbitUpperRow076 ⟨j.val, hij⟩
  · exact orbitUpperRow077 ⟨j.val, hij⟩
  · exact orbitUpperRow078 ⟨j.val, hij⟩
  · exact orbitUpperRow079 ⟨j.val, hij⟩
  · exact orbitUpperRow080 ⟨j.val, hij⟩
  · exact orbitUpperRow081 ⟨j.val, hij⟩
  · exact orbitUpperRow082 ⟨j.val, hij⟩
  · exact orbitUpperRow083 ⟨j.val, hij⟩
  · exact orbitUpperRow084 ⟨j.val, hij⟩
  · exact orbitUpperRow085 ⟨j.val, hij⟩
  · exact orbitUpperRow086 ⟨j.val, hij⟩
  · exact orbitUpperRow087 ⟨j.val, hij⟩
  · exact orbitUpperRow088 ⟨j.val, hij⟩
  · exact orbitUpperRow089 ⟨j.val, hij⟩
  · exact orbitUpperRow090 ⟨j.val, hij⟩
  · exact orbitUpperRow091 ⟨j.val, hij⟩
  · exact orbitUpperRow092 ⟨j.val, hij⟩
  · exact orbitUpperRow093 ⟨j.val, hij⟩
  · exact orbitUpperRow094 ⟨j.val, hij⟩
  · exact orbitUpperRow095 ⟨j.val, hij⟩
  · exact orbitUpperRow096 ⟨j.val, hij⟩
  · exact orbitUpperRow097 ⟨j.val, hij⟩
  · exact orbitUpperRow098 ⟨j.val, hij⟩
  · exact orbitUpperRow099 ⟨j.val, hij⟩
  · exact orbitUpperRow100 ⟨j.val, hij⟩
  · exact orbitUpperRow101 ⟨j.val, hij⟩
  · exact orbitUpperRow102 ⟨j.val, hij⟩
  · exact orbitUpperRow103 ⟨j.val, hij⟩
  · exact orbitUpperRow104 ⟨j.val, hij⟩
  · exact orbitUpperRow105 ⟨j.val, hij⟩
  · exact orbitUpperRow106 ⟨j.val, hij⟩
  · exact orbitUpperRow107 ⟨j.val, hij⟩
  · exact orbitUpperRow108 ⟨j.val, hij⟩
  · exact orbitUpperRow109 ⟨j.val, hij⟩
  · exact orbitUpperRow110 ⟨j.val, hij⟩
  · exact orbitUpperRow111 ⟨j.val, hij⟩
  · exact orbitUpperRow112 ⟨j.val, hij⟩
  · exact orbitUpperRow113 ⟨j.val, hij⟩
  · exact orbitUpperRow114 ⟨j.val, hij⟩
  · exact orbitUpperRow115 ⟨j.val, hij⟩
  · exact orbitUpperRow116 ⟨j.val, hij⟩
  · exact orbitUpperRow117 ⟨j.val, hij⟩
  · exact orbitUpperRow118 ⟨j.val, hij⟩
  · exact orbitUpperRow119 ⟨j.val, hij⟩
  · exact orbitUpperRow120 ⟨j.val, hij⟩
  · exact orbitUpperRow121 ⟨j.val, hij⟩
  · exact orbitUpperRow122 ⟨j.val, hij⟩
  · exact orbitUpperRow123 ⟨j.val, hij⟩
  · exact orbitUpperRow124 ⟨j.val, hij⟩
  · exact orbitUpperRow125 ⟨j.val, hij⟩
  · exact orbitUpperRow126 ⟨j.val, hij⟩
  · exact orbitUpperRow127 ⟨j.val, hij⟩
  · exact orbitUpperRow128 ⟨j.val, hij⟩
  · exact orbitUpperRow129 ⟨j.val, hij⟩
  · exact orbitUpperRow130 ⟨j.val, hij⟩
  · exact orbitUpperRow131 ⟨j.val, hij⟩
  · exact orbitUpperRow132 ⟨j.val, hij⟩
  · exact orbitUpperRow133 ⟨j.val, hij⟩
  · exact orbitUpperRow134 ⟨j.val, hij⟩
  · exact orbitUpperRow135 ⟨j.val, hij⟩
  · exact orbitUpperRow136 ⟨j.val, hij⟩
  · exact orbitUpperRow137 ⟨j.val, hij⟩
  · exact orbitUpperRow138 ⟨j.val, hij⟩
  · exact orbitUpperRow139 ⟨j.val, hij⟩
  · exact orbitUpperRow140 ⟨j.val, hij⟩
  · exact orbitUpperRow141 ⟨j.val, hij⟩
  · exact orbitUpperRow142 ⟨j.val, hij⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitMinorFast_diag : ∀ i : Fin 143,
    orbitMinorFast i i = 1 ∨ orbitMinorFast i i = -1 := by
  decide +kernel

theorem orbitMinor_diag : ∀ i : Fin 143, orbitMinor i i = 1 ∨ orbitMinor i i = -1 := by
  intro i
  simpa only [orbitMinorFast_eq] using orbitMinorFast_diag i

theorem isUnit_det_orbitMinor : IsUnit orbitMinor.det := by
  have hup : orbitMinor.BlockTriangular id := fun i j hij => orbitMinor_upper i j hij
  rw [Matrix.det_of_upperTriangular hup]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i _ => ?_
  rcases orbitMinor_diag i with h | h <;> rw [h]
  · exact isUnit_one
  · exact isUnit_one.neg

section Field

variable (K : Type) [Field K]

theorem orbitGens_minor (i j : Fin 143) :
    orbitGens K (kept i) (squareVariableNumber.symm (orbitCoordNum j)) =
      (orbitMinor.map (Int.castRingHom K)) i j := by
  rw [orbitGens_cast]
  rfl

theorem kept_independent : LinearIndependent K (fun i => orbitGens K (kept i)) := by
  have hu : IsUnit (orbitMinor.map (Int.castRingHom K)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_det_orbitMinor.map _
  have h : LinearIndependent K (orbitMinor.map (Int.castRingHom K)).row :=
    Matrix.linearIndependent_rows_of_isUnit hu
  apply LinearIndependent.of_comp
    (LinearMap.funLeft K K fun j => squareVariableNumber.symm (orbitCoordNum j))
  convert h using 1
  funext i j
  exact orbitGens_minor K i j

/-! ### The three central relations -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kept_or_excluded : ∀ n : Fin 146, (∃ i, kept i = n) ∨ ∃ g, excl g = n := by
  intro n
  fin_cases n
  · exact Or.inr ⟨0, by decide +kernel⟩
  · exact Or.inl ⟨0, by decide +kernel⟩
  · exact Or.inl ⟨1, by decide +kernel⟩
  · exact Or.inl ⟨2, by decide +kernel⟩
  · exact Or.inl ⟨3, by decide +kernel⟩
  · exact Or.inl ⟨41, by decide +kernel⟩
  · exact Or.inl ⟨4, by decide +kernel⟩
  · exact Or.inl ⟨5, by decide +kernel⟩
  · exact Or.inl ⟨6, by decide +kernel⟩
  · exact Or.inl ⟨7, by decide +kernel⟩
  · exact Or.inl ⟨42, by decide +kernel⟩
  · exact Or.inl ⟨8, by decide +kernel⟩
  · exact Or.inl ⟨9, by decide +kernel⟩
  · exact Or.inl ⟨10, by decide +kernel⟩
  · exact Or.inl ⟨11, by decide +kernel⟩
  · exact Or.inl ⟨43, by decide +kernel⟩
  · exact Or.inr ⟨1, by decide +kernel⟩
  · exact Or.inl ⟨12, by decide +kernel⟩
  · exact Or.inl ⟨13, by decide +kernel⟩
  · exact Or.inl ⟨14, by decide +kernel⟩
  · exact Or.inl ⟨15, by decide +kernel⟩
  · exact Or.inl ⟨44, by decide +kernel⟩
  · exact Or.inl ⟨16, by decide +kernel⟩
  · exact Or.inl ⟨17, by decide +kernel⟩
  · exact Or.inl ⟨18, by decide +kernel⟩
  · exact Or.inl ⟨19, by decide +kernel⟩
  · exact Or.inl ⟨45, by decide +kernel⟩
  · exact Or.inl ⟨20, by decide +kernel⟩
  · exact Or.inl ⟨21, by decide +kernel⟩
  · exact Or.inl ⟨22, by decide +kernel⟩
  · exact Or.inl ⟨23, by decide +kernel⟩
  · exact Or.inl ⟨46, by decide +kernel⟩
  · exact Or.inr ⟨2, by decide +kernel⟩
  · exact Or.inl ⟨24, by decide +kernel⟩
  · exact Or.inl ⟨25, by decide +kernel⟩
  · exact Or.inl ⟨26, by decide +kernel⟩
  · exact Or.inl ⟨27, by decide +kernel⟩
  · exact Or.inl ⟨37, by decide +kernel⟩
  · exact Or.inl ⟨28, by decide +kernel⟩
  · exact Or.inl ⟨29, by decide +kernel⟩
  · exact Or.inl ⟨30, by decide +kernel⟩
  · exact Or.inl ⟨31, by decide +kernel⟩
  · exact Or.inl ⟨38, by decide +kernel⟩
  · exact Or.inl ⟨32, by decide +kernel⟩
  · exact Or.inl ⟨33, by decide +kernel⟩
  · exact Or.inl ⟨34, by decide +kernel⟩
  · exact Or.inl ⟨35, by decide +kernel⟩
  · exact Or.inl ⟨39, by decide +kernel⟩
  · exact Or.inl ⟨47, by decide +kernel⟩
  · exact Or.inl ⟨48, by decide +kernel⟩
  · exact Or.inl ⟨49, by decide +kernel⟩
  · exact Or.inl ⟨50, by decide +kernel⟩
  · exact Or.inl ⟨51, by decide +kernel⟩
  · exact Or.inl ⟨52, by decide +kernel⟩
  · exact Or.inl ⟨53, by decide +kernel⟩
  · exact Or.inl ⟨54, by decide +kernel⟩
  · exact Or.inl ⟨55, by decide +kernel⟩
  · exact Or.inl ⟨56, by decide +kernel⟩
  · exact Or.inl ⟨57, by decide +kernel⟩
  · exact Or.inl ⟨58, by decide +kernel⟩
  · exact Or.inl ⟨36, by decide +kernel⟩
  · exact Or.inl ⟨40, by decide +kernel⟩
  · exact Or.inl ⟨59, by decide +kernel⟩
  · exact Or.inl ⟨60, by decide +kernel⟩
  · exact Or.inl ⟨61, by decide +kernel⟩
  · exact Or.inl ⟨62, by decide +kernel⟩
  · exact Or.inl ⟨63, by decide +kernel⟩
  · exact Or.inl ⟨64, by decide +kernel⟩
  · exact Or.inl ⟨65, by decide +kernel⟩
  · exact Or.inl ⟨66, by decide +kernel⟩
  · exact Or.inl ⟨67, by decide +kernel⟩
  · exact Or.inl ⟨68, by decide +kernel⟩
  · exact Or.inl ⟨69, by decide +kernel⟩
  · exact Or.inl ⟨70, by decide +kernel⟩
  · exact Or.inl ⟨71, by decide +kernel⟩
  · exact Or.inl ⟨72, by decide +kernel⟩
  · exact Or.inl ⟨73, by decide +kernel⟩
  · exact Or.inl ⟨74, by decide +kernel⟩
  · exact Or.inl ⟨75, by decide +kernel⟩
  · exact Or.inl ⟨76, by decide +kernel⟩
  · exact Or.inl ⟨77, by decide +kernel⟩
  · exact Or.inl ⟨78, by decide +kernel⟩
  · exact Or.inl ⟨79, by decide +kernel⟩
  · exact Or.inl ⟨80, by decide +kernel⟩
  · exact Or.inl ⟨81, by decide +kernel⟩
  · exact Or.inl ⟨82, by decide +kernel⟩
  · exact Or.inl ⟨83, by decide +kernel⟩
  · exact Or.inl ⟨84, by decide +kernel⟩
  · exact Or.inl ⟨85, by decide +kernel⟩
  · exact Or.inl ⟨86, by decide +kernel⟩
  · exact Or.inl ⟨87, by decide +kernel⟩
  · exact Or.inl ⟨88, by decide +kernel⟩
  · exact Or.inl ⟨89, by decide +kernel⟩
  · exact Or.inl ⟨90, by decide +kernel⟩
  · exact Or.inl ⟨91, by decide +kernel⟩
  · exact Or.inl ⟨92, by decide +kernel⟩
  · exact Or.inl ⟨93, by decide +kernel⟩
  · exact Or.inl ⟨94, by decide +kernel⟩
  · exact Or.inl ⟨95, by decide +kernel⟩
  · exact Or.inl ⟨96, by decide +kernel⟩
  · exact Or.inl ⟨97, by decide +kernel⟩
  · exact Or.inl ⟨98, by decide +kernel⟩
  · exact Or.inl ⟨99, by decide +kernel⟩
  · exact Or.inl ⟨100, by decide +kernel⟩
  · exact Or.inl ⟨101, by decide +kernel⟩
  · exact Or.inl ⟨102, by decide +kernel⟩
  · exact Or.inl ⟨103, by decide +kernel⟩
  · exact Or.inl ⟨104, by decide +kernel⟩
  · exact Or.inl ⟨105, by decide +kernel⟩
  · exact Or.inl ⟨106, by decide +kernel⟩
  · exact Or.inl ⟨107, by decide +kernel⟩
  · exact Or.inl ⟨108, by decide +kernel⟩
  · exact Or.inl ⟨109, by decide +kernel⟩
  · exact Or.inl ⟨110, by decide +kernel⟩
  · exact Or.inl ⟨111, by decide +kernel⟩
  · exact Or.inl ⟨112, by decide +kernel⟩
  · exact Or.inl ⟨113, by decide +kernel⟩
  · exact Or.inl ⟨114, by decide +kernel⟩
  · exact Or.inl ⟨115, by decide +kernel⟩
  · exact Or.inl ⟨116, by decide +kernel⟩
  · exact Or.inl ⟨117, by decide +kernel⟩
  · exact Or.inl ⟨118, by decide +kernel⟩
  · exact Or.inl ⟨119, by decide +kernel⟩
  · exact Or.inl ⟨120, by decide +kernel⟩
  · exact Or.inl ⟨121, by decide +kernel⟩
  · exact Or.inl ⟨122, by decide +kernel⟩
  · exact Or.inl ⟨123, by decide +kernel⟩
  · exact Or.inl ⟨124, by decide +kernel⟩
  · exact Or.inl ⟨125, by decide +kernel⟩
  · exact Or.inl ⟨126, by decide +kernel⟩
  · exact Or.inl ⟨127, by decide +kernel⟩
  · exact Or.inl ⟨128, by decide +kernel⟩
  · exact Or.inl ⟨129, by decide +kernel⟩
  · exact Or.inl ⟨130, by decide +kernel⟩
  · exact Or.inl ⟨131, by decide +kernel⟩
  · exact Or.inl ⟨132, by decide +kernel⟩
  · exact Or.inl ⟨133, by decide +kernel⟩
  · exact Or.inl ⟨134, by decide +kernel⟩
  · exact Or.inl ⟨135, by decide +kernel⟩
  · exact Or.inl ⟨136, by decide +kernel⟩
  · exact Or.inl ⟨137, by decide +kernel⟩
  · exact Or.inl ⟨138, by decide +kernel⟩
  · exact Or.inl ⟨139, by decide +kernel⟩
  · exact Or.inl ⟨140, by decide +kernel⟩
  · exact Or.inl ⟨141, by decide +kernel⟩
  · exact Or.inl ⟨142, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relList_not_excluded :
    ∀ g : Fin 3, ∀ y ∈ relList g, ∀ k : Fin 3, y.1 ≠ excl k := by
  intro g
  fin_cases g <;> decide +kernel

theorem relList_kept : ∀ g : Fin 3, ∀ y ∈ relList g, ∃ i, kept i = y.1 := by
  intro g y hy
  rcases kept_or_excluded y.1 with h | ⟨k, hk⟩
  · exact h
  · exact (relList_not_excluded g y hy k hk.symm).elim

-- Central diagonal generators and term scalings act by a scalar on
-- each individual coordinate, independently of the decomposition.
private def orbitOnes : Decomposition ℤ SquareVertex SquareSummand where
  u := fun _ _ => 1
  v := fun _ _ => 1
  w := fun _ _ => 1

private abbrev orbitDiagonal (n : Fin 146) : Prop :=
  n.val < 48 → n.val % 16 / 4 = n.val % 4

private theorem orbitCoord_factor (n : Fin 146) (hd : orbitDiagonal n)
    (x : Variable SquareVertex SquareSummand) :
    orbitCoord pointDec n x = orbitCoord orbitOnes n x * point x := by
  rcases x with ⟨s, m, a, b⟩
  by_cases hn : n.val < 48
  · simp only [orbitCoord, if_pos hn, hd hn]
    cases m <;>
      simp only [Decomposition.vertexUnitCoefficient, orbitOnes, pointDec] <;>
      split_ifs <;> subst_vars <;> simp
  · simp only [orbitCoord, if_neg hn]
    cases m <;>
      simp only [FamilyParameters.termUnitCoefficient, orbitOnes, pointDec] <;>
      split_ifs <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem excl_diagonal : ∀ g : Fin 3, orbitDiagonal (excl g) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relList_diagonal : ∀ g : Fin 3, ∀ y ∈ relList g, orbitDiagonal y.1 := by
  intro g
  fin_cases g <;> decide +kernel

private theorem rel_sum_factor (x : Variable SquareVertex SquareSummand)
    (l : List (Fin 146 × ℤ)) (h : ∀ y ∈ l, orbitDiagonal y.1) :
    ((l.map fun y => y.2 * orbitCoord pointDec y.1 x).sum) =
      ((l.map fun y => y.2 * orbitCoord orbitOnes y.1 x).sum) * point x := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [orbitCoord_factor y.1 (h y (by simp)) x,
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    ring

-- Verify the scalar weights, not the actual coordinates of pointDec.
private abbrev relationWeightCheck (g : Fin 3) (x : Fin 2352) : Prop :=
  orbitCoord orbitOnes (excl g) (squareVariableNumber.symm x) =
    ((relList g).map fun y => y.2 * orbitCoord orbitOnes y.1 (squareVariableNumber.symm x)).sum

private def relationWeightIndex (q : Fin 49) (r : Fin 48) : Fin 2352 :=
  ⟨48 * q.val + r.val, by have hq := q.isLt; have hr := r.isLt; omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock00 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 0 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock01 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 1 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock02 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 2 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock03 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 3 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock04 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 4 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock05 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 5 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock06 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 6 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock07 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 7 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock08 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 8 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock09 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 9 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock10 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 10 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock11 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 11 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock12 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 12 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock13 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 13 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock14 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 14 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock15 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 15 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock16 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 16 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock17 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 17 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock18 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 18 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock19 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 19 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock20 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 20 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock21 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 21 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock22 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 22 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock23 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 23 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock24 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 24 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock25 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 25 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock26 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 26 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock27 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 27 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock28 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 28 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock29 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 29 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock30 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 30 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock31 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 31 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock32 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 32 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock33 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 33 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock34 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 34 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock35 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 35 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock36 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 36 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock37 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 37 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock38 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 38 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock39 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 39 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock40 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 40 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock41 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 41 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock42 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 42 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock43 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 43 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock44 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 44 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock45 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 45 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock46 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 46 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock47 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 47 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relationWeightBlock48 : ∀ g : Fin 3, ∀ r : Fin 48,
    relationWeightCheck g (relationWeightIndex 48 r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem relation_weight_block (g : Fin 3) (q : Fin 49) (r : Fin 48) :
    relationWeightCheck g (relationWeightIndex q r) := by
  fin_cases q
  · exact relationWeightBlock00 g r
  · exact relationWeightBlock01 g r
  · exact relationWeightBlock02 g r
  · exact relationWeightBlock03 g r
  · exact relationWeightBlock04 g r
  · exact relationWeightBlock05 g r
  · exact relationWeightBlock06 g r
  · exact relationWeightBlock07 g r
  · exact relationWeightBlock08 g r
  · exact relationWeightBlock09 g r
  · exact relationWeightBlock10 g r
  · exact relationWeightBlock11 g r
  · exact relationWeightBlock12 g r
  · exact relationWeightBlock13 g r
  · exact relationWeightBlock14 g r
  · exact relationWeightBlock15 g r
  · exact relationWeightBlock16 g r
  · exact relationWeightBlock17 g r
  · exact relationWeightBlock18 g r
  · exact relationWeightBlock19 g r
  · exact relationWeightBlock20 g r
  · exact relationWeightBlock21 g r
  · exact relationWeightBlock22 g r
  · exact relationWeightBlock23 g r
  · exact relationWeightBlock24 g r
  · exact relationWeightBlock25 g r
  · exact relationWeightBlock26 g r
  · exact relationWeightBlock27 g r
  · exact relationWeightBlock28 g r
  · exact relationWeightBlock29 g r
  · exact relationWeightBlock30 g r
  · exact relationWeightBlock31 g r
  · exact relationWeightBlock32 g r
  · exact relationWeightBlock33 g r
  · exact relationWeightBlock34 g r
  · exact relationWeightBlock35 g r
  · exact relationWeightBlock36 g r
  · exact relationWeightBlock37 g r
  · exact relationWeightBlock38 g r
  · exact relationWeightBlock39 g r
  · exact relationWeightBlock40 g r
  · exact relationWeightBlock41 g r
  · exact relationWeightBlock42 g r
  · exact relationWeightBlock43 g r
  · exact relationWeightBlock44 g r
  · exact relationWeightBlock45 g r
  · exact relationWeightBlock46 g r
  · exact relationWeightBlock47 g r
  · exact relationWeightBlock48 g r

private theorem relation_weight (g : Fin 3) (x : Fin 2352) :
    relationWeightCheck g x := by
  let q : Fin 49 := ⟨x.val / 48, by have h := x.isLt; omega⟩
  let r : Fin 48 := ⟨x.val % 48, Nat.mod_lt _ (by decide)⟩
  have hx : relationWeightIndex q r = x := by
    apply Fin.ext
    change 48 * (x.val / 48) + x.val % 48 = x.val
    omega
  rw [← hx]
  exact relation_weight_block g q r

theorem relation_int : ∀ g : Fin 3, ∀ x : Fin 2352,
    orbitCoord pointDec (excl g) (squareVariableNumber.symm x) =
      ((relList g).map fun y => y.2 * orbitCoord pointDec y.1 (squareVariableNumber.symm x)).sum := by
  intro g x
  rw [orbitCoord_factor (excl g) (excl_diagonal g) (squareVariableNumber.symm x),
    rel_sum_factor (squareVariableNumber.symm x) (relList g) (relList_diagonal g)]
  exact congrArg (fun z : ℤ => z * point (squareVariableNumber.symm x)) (relation_weight g x)

theorem list_sum_apply {ι : Type*} (l : List ι) (F : ι → Variable SquareVertex SquareSummand → K)
    (x : Variable SquareVertex SquareSummand) :
    (l.map F).sum x = (l.map fun y => F y x).sum := by
  induction l with
  | nil => simp
  | cons y ys ih => simp [ih]

theorem orbitGens_excl (g : Fin 3) :
    orbitGens K (excl g) = ((relList g).map fun y => (y.2 : K) • orbitGens K y.1).sum := by
  funext x
  rw [list_sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, orbitGens_cast]
  have h := relation_int g (squareVariableNumber x)
  rw [Equiv.symm_apply_apply] at h
  rw [h]
  simp [Int.cast_list_sum, List.map_map, Function.comp_def]

theorem list_sum_mem {ι : Type*} {S : Submodule K (Variable SquareVertex SquareSummand → K)}
    (l : List ι) (F : ι → Variable SquareVertex SquareSummand → K) (h : ∀ y ∈ l, F y ∈ S) :
    (l.map F).sum ∈ S := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    exact S.add_mem (h y (by simp)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem orbit_span_eq : Submodule.span K (Set.range (orbitGens K)) =
    Submodule.span K (Set.range fun i => orbitGens K (kept i)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rcases kept_or_excluded n with ⟨i, rfl⟩ | ⟨g, rfl⟩
    · exact Submodule.subset_span ⟨i, rfl⟩
    · rw [SetLike.mem_coe, orbitGens_excl K g]
      apply list_sum_mem K
      intro y hy
      obtain ⟨i, hi⟩ := relList_kept g y hy
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨i, congrArg (orbitGens K) hi⟩
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨kept i, rfl⟩

/-- **The orbit generators span a space of dimension 143**, over every field. -/
theorem orbit_finrank : Module.finrank K (Submodule.span K (Set.range (orbitGens K))) = 143 := by
  rw [orbit_span_eq K, finrank_span_eq_card (kept_independent K), Fintype.card_fin]

end Field

end Brent.LWH
