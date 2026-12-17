import Proofs.algebraic_height_house_bound_3

noncomputable section
namespace bounded_height_framework.F
open NumberField UniqueFactorizationMonoid
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex zmod_char_group_homomorphism factorization_exponent_stability_result)

namespace ideal_factorization_norm_decomposition

theorem ex_of_le_r_sq {r v : ℕ} (boolean_component_weight : 0 < v) (h : v ≤ r ^ 2) : ex r (zmod_char_group_homomorphism r v) = v ∧ factorization_exponent_stability_result r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => boolean_component_weight.ne' (congrArg Fin.val e)
  simp only [ex, zmod_char_group_homomorphism, factorization_exponent_stability_result, h, ↓reduceDIte, ↓reduceIte, this, and_self]

theorem ex_of_gt_r_sq {r v : ℕ} (h : r ^ 2 < v) : ex r (zmod_char_group_homomorphism r v) = r ∧ factorization_exponent_stability_result r v = v / r := by
  simp only [ex, zmod_char_group_homomorphism, factorization_exponent_stability_result, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

theorem ex_mul_companion_le {r v : ℕ} (boolean_component_weight : 0 < v) : ex r (zmod_char_group_homomorphism r v) * factorization_exponent_stability_result r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_of_le_r_sq boolean_component_weight h).2, (ex_of_le_r_sq boolean_component_weight h).1, mul_one]
  · rw [(ex_of_gt_r_sq h).2, (ex_of_gt_r_sq h).1]
    exact Nat.mul_div_le v r

theorem ex_minus_one_times_lower_bound {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (boolean_component_weight : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (zmod_char_group_homomorphism r v) : ℝ) - 1) * factorization_exponent_stability_result r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_of_le_r_sq boolean_component_weight h).2, (ex_of_le_r_sq boolean_component_weight h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(ex_of_gt_r_sq h).2, (ex_of_gt_r_sq h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]

def partial_r_power_decomposition (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with zmod_char_group_homomorphism r ((normalizedFactors I).count P) = j,
    P ^ factorization_exponent_stability_result r ((normalizedFactors I).count P)

theorem normalized_factor_count_positive {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)

theorem abs_norm_prime_ideal_nonzero {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)

theorem log_abs_norm_product (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)

theorem ideal_equals_product_of_normalized_factors {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)

theorem ideal_norm_product_decomposition (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, partial_r_power_decomposition r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (zmod_char_group_homomorphism r ((normalizedFactors I).count P)) * factorization_exponent_stability_result r ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => zmod_char_group_homomorphism r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [partial_r_power_decomposition, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]

theorem ideal_norm_log_decomposition (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (partial_r_power_decomposition r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with zmod_char_group_homomorphism r ((normalizedFactors I).count P) = j,
        (factorization_exponent_stability_result r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [partial_r_power_decomposition]
  exact log_abs_norm_product _ _ fun P hP => abs_norm_prime_ideal_nonzero (Finset.mem_filter.1 hP).1

end ideal_factorization_norm_decomposition

open ideal_factorization_norm_decomposition in
theorem ideal_power_factorization_bound_trivial : smooth_factorization_bound := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨partial_r_power_decomposition r I, ?_, ?_⟩
  · rw [ideal_norm_product_decomposition]
    conv_rhs => rw [← ideal_equals_product_of_normalized_factors hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (ex_mul_companion_le (normalized_factor_count_positive hP))
  · have log_abs_norm_sum : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← ideal_equals_product_of_normalized_factors hI]
      exact log_abs_norm_product _ _ fun P hP => abs_norm_prime_ideal_nonzero hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (partial_r_power_decomposition r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset, ((ex r (zmod_char_group_homomorphism r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((factorization_exponent_stability_result r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [ideal_norm_log_decomposition, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => zmod_char_group_homomorphism r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, log_abs_norm_sum, ideal_log_norm_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := ex_minus_one_times_lower_bound hr1 (normalized_factor_count_positive hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring

end bounded_height_framework.F
