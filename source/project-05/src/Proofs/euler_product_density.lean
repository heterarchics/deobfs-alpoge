module
public import Proofs.power_divisibility_density

public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset Real Filter Topology

private lemma euler_phi_one {q : ℕ} (hq : 0 < q) : count_divisibility_mod_p_k X q = 1 := by
  unfold count_divisibility_mod_p_k
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext m
  simp only [eval_X, mem_filter, mem_range, mem_singleton, Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨hm, hd⟩
    exact Nat.eq_zero_of_dvd_of_lt hd hm
  · rintro rfl
    exact ⟨hq, dvd_zero q⟩

private def product_one_minus_inv_sq_primes (n : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesBelow n, (1 - ((p : ℝ) ^ 2)⁻¹)

private lemma euler_product_tendsto_six_over_pi_sq :
    Tendsto product_one_minus_inv_sq_primes atTop (𝓝 (6 / π ^ 2)) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hz := (riemannZeta_eulerProduct hs).inv₀ (by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero _ (by exact_mod_cast pi_ne_zero)) (by norm_num))
  rw [riemannZeta_two] at hz
  have hasFDeriv_re_of_hasDerivAt := (Complex.continuous_re.tendsto _).comp hz
  have key : ∀ n : ℕ, ((∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹)⁻¹) =
      ((product_one_minus_inv_sq_primes n : ℝ) : ℂ) := by
    intro n
    rw [← Finset.prod_inv_distrib]
    simp only [inv_inv, product_one_minus_inv_sq_primes, Complex.ofReal_prod, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.cpow_neg, Complex.cpow_ofNat]
  have complex_sign_to_zmod2 : ((((π : ℂ) ^ 2 / 6)⁻¹).re) = 6 / π ^ 2 := by
    rw [inv_div, show (6 : ℂ) / (π : ℂ) ^ 2 = ((6 / π ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_re _
  rw [complex_sign_to_zmod2] at hasFDeriv_re_of_hasDerivAt
  refine hasFDeriv_re_of_hasDerivAt.congr (fun n => ?_)
  simp only [Function.comp_apply, key, Complex.ofReal_re]

private lemma one_minus_inv_sq_bounds (p : ℕ) :
    0 ≤ 1 - ((p : ℝ) ^ 2)⁻¹ ∧ 1 - ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  refine ⟨?_, by simp [inv_nonneg]⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp)
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)

private lemma euler_factor_antitone : Antitone product_one_minus_inv_sq_primes := by
  intro m n hmn
  unfold product_one_minus_inv_sq_primes
  have hsub : Nat.primesBelow m ⊆ Nat.primesBelow n := by
    intro p hp
    simp only [Nat.primesBelow, mem_filter, mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 hmn, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun p _ => (one_minus_inv_sq_bounds p).1) ?_
  exact Finset.prod_le_one₀ (fun p _ => (one_minus_inv_sq_bounds p).1)
    (fun p _ => (one_minus_inv_sq_bounds p).2)

theorem sum_equals_six_over_pi_squared : singular_series_density_at_two_equals_six_over_pi_squared_local_density_root_counting := by
  unfold singular_series_density_at_two_equals_six_over_pi_squared_local_density_root_counting singular_series_density
  have hfac : ∀ z : ℕ, (∏ p ∈ (range (z + 1)).filter Nat.Prime,
      (1 - (count_divisibility_mod_p_k X (p ^ 2) : ℝ) / (p : ℝ) ^ 2)) =
        product_one_minus_inv_sq_primes (z + 1) := by
    intro z
    unfold product_one_minus_inv_sq_primes Nat.primesBelow
    refine prod_congr rfl fun p hp => ?_
    have hp0 : 0 < p ^ 2 := pow_pos (mem_filter.mp hp).2.pos 2
    rw [euler_phi_one hp0, Nat.cast_one, one_div]
  simp only [hfac]
  have hanti : Antitone fun z : ℕ => product_one_minus_inv_sq_primes (z + 1) :=
    fun a b hab => euler_factor_antitone (Nat.add_le_add_right hab 1)
  have hbdd : BddBelow (Set.range fun z : ℕ => product_one_minus_inv_sq_primes (z + 1)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact prod_nonneg fun p _ => (one_minus_inv_sq_bounds p).1⟩
  exact tendsto_nhds_unique (tendsto_atTop_ciInf hanti hbdd)
    (euler_product_tendsto_six_over_pi_sq.comp (tendsto_add_atTop_nat 1))

end valuation_height_bounds_4.residue_field_derivations
