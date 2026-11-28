import Brent.Formal.PowerSeriesAdic
import Brent.CM.LiftInstance

/-! Coefficientwise base change of centered formal substitutions and their
inverses. No inversion of a nonunit and no finite-order truncation assumption. -/
namespace Brent.Formal
open MvPowerSeries Finsupp
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]
variable {σ τ : Type*} [Fintype σ] [DecidableEq σ]

/-- The coefficient of degree `d` uses only finitely many input monomials,
all of degree at most `d.degree`. -/
noncomputable def exponentBox (n : ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact Finset.univ.image (fun a : σ → Fin (n + 1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (a i).val))

theorem mem_exponentBox {m : σ →₀ ℕ} {n : ℕ} (h : m.degree ≤ n) :
    m ∈ exponentBox n := by
  classical
  apply Finset.mem_image.mpr
  let a : σ → Fin (n + 1) := fun i => ⟨m i, by have := (le_degree i m).trans h; omega⟩
  refine ⟨a, Finset.mem_univ _, ?_⟩
  ext i
  simp [a]

private theorem subst_support_bound (m : τ →₀ ℕ)
    (a : σ → MvPowerSeries τ R)
    (ha : ∀ i, constantCoeff (a i) = 0) (g : MvPowerSeries σ R) :
    Function.support (fun d : σ →₀ ℕ =>
      coeff d g • coeff m (d.prod fun i e => a i ^ e)) ⊆
        (↑(exponentBox (σ := σ) m.degree) : Set (σ →₀ ℕ)) := by
  classical
  intro d hd
  by_contra hn
  have hdeg : m.degree < d.degree := lt_of_not_ge (fun h => hn (mem_exponentBox h))
  have hlow : LowZero d.degree (d.prod fun i e => a i ^ e) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.degree_eq_sum]
    exact prod_lowZero (fun i => lowZero_one_of_constantCoeff (ha i)) d _
  apply hd
  change coeff d g • coeff m (d.prod fun i e => a i ^ e) = 0
  rw [hlow m hdeg, smul_zero]

/-- Centered substitution is natural under any coefficient ring homomorphism. -/
theorem map_subst_centered (ρ : R →+* S) {b : σ → MvPowerSeries τ R}
    (hb : ∀ i, constantCoeff (b i) = 0) (f : MvPowerSeries σ R) :
    MvPowerSeries.map ρ (subst b f) =
      subst (fun i => MvPowerSeries.map ρ (b i)) (MvPowerSeries.map ρ f) := by
  classical
  let b' : σ → MvPowerSeries τ S := fun i => MvPowerSeries.map ρ (b i)
  have hb' : ∀ i, constantCoeff (b' i) = 0 := by
    intro i
    change constantCoeff (MvPowerSeries.map ρ (b i)) = 0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hb i, map_zero]
  ext m
  rw [coeff_map, coeff_subst (hasSubst_of_constantCoeff_zero hb),
    coeff_subst (hasSubst_of_constantCoeff_zero hb')]
  have h₁ : (∑ᶠ d : σ →₀ ℕ, coeff d f • coeff m (d.prod fun i e => b i ^ e)) =
      ∑ d ∈ exponentBox m.degree, coeff d f • coeff m (d.prod fun i e => b i ^ e) :=
    finsum_eq_sum_of_support_subset _ (subst_support_bound m b hb f)
  have h₂ : (∑ᶠ d : σ →₀ ℕ, coeff d (MvPowerSeries.map ρ f) •
      coeff m (d.prod fun i e => b' i ^ e)) =
      ∑ d ∈ exponentBox m.degree, coeff d (MvPowerSeries.map ρ f) •
        coeff m (d.prod fun i e => b' i ^ e) :=
    finsum_eq_sum_of_support_subset _ (subst_support_bound m b' hb' (MvPowerSeries.map ρ f))
  rw [h₁, h₂, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [smul_eq_mul, map_mul, coeff_map]
  have hprod : MvPowerSeries.map ρ (d.prod fun i e => b i ^ e) =
      d.prod fun i e => b' i ^ e := by
    simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_pow, b']
  rw [← hprod, coeff_map]

/-- An inverse coordinate tuple stays an inverse tuple after base change. -/
theorem inverse_tuple_baseChange (ρ : R →+* S)
    (a b : σ → MvPowerSeries σ R)
    (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst b (a i) = X i)
    (hba : ∀ i, subst a (b i) = X i) :
    (∀ i, subst (fun j => MvPowerSeries.map ρ (b j))
      (MvPowerSeries.map ρ (a i)) = X i) ∧
    (∀ i, subst (fun j => MvPowerSeries.map ρ (a j))
      (MvPowerSeries.map ρ (b i)) = X i) := by
  constructor
  · intro i
    rw [← map_subst_centered ρ hb, hab i]
    simp
  · intro i
    rw [← map_subst_centered ρ ha, hba i]
    simp

/-- Normal substitution, in particular setting the new normal coordinates to
zero after applying the inverse, commutes with reduction modulo three. -/
theorem normal_substitution_mod3
    (b : σ → MvPowerSeries τ Brent.Z3.R0)
    (hb : ∀ i, constantCoeff (b i) = 0)
    (f : MvPowerSeries σ Brent.Z3.R0) :
    MvPowerSeries.map Brent.CM.LiftInstance.rho3 (subst b f) =
      subst (fun i => MvPowerSeries.map Brent.CM.LiftInstance.rho3 (b i))
        (MvPowerSeries.map Brent.CM.LiftInstance.rho3 f) :=
  map_subst_centered _ hb f

end Brent.Formal
