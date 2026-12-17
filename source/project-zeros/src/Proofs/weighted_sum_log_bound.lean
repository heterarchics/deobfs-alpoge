module

public import Proofs.explicit_formula_smooth_sum
public import Proofs.log_transform_integrability
public import Proofs.integral_log_inequality
public import Proofs.integral_log_bound

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace spectral_character_approximation.log_integral_indicator_bounds

open main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bound_under_scaling (E : main_structure_spectral_character_approximation L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : main_structure_spectral_character_approximation.quotient_valid_sections L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (energy_set_pos : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (cone_satisfaction : ∀ σ j, j < E.alg_closure_zmod_p_unitary_approximation_setup →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ∨ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) < v) →
      ∀ μ ∈ E.union_of_sets_for_block j, g σ (Real.log (a₀ / μ)) = c σ j)
    (Z U : ℝ) :
    a₀ * prime_power_integral_sum E.P E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms Z U g -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) / E.P *
          ((J + 1) * E.eta_times_n1_minus_one + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.galois_averaged_triple_sum c := by
  classical
  have hgB : ∀ σ u, |g σ u| ≤ n := fun σ u => by rw [abs_of_nonneg (hg0 σ u)]; exact hgn σ u
  set R := (Finset.Icc 1 ⌊Z⌋₊).filter (fun k => (E.P : ℝ) ^ k ≤ Z) with hR
  set C : ℝ := (J + 1) * E.eta_times_n1_minus_one + 1 / ((E.N₁ : ℝ) - 1) with hC
  set h_mu_tensor : ℝ := E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) with hμt
  set T : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ := fun k τ j =>
    if j + k * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup then E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * (c (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) else 0
    with hT
  have hN1 : (1 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
    linarith
  have h_eta_times_n1 : 0 ≤ E.eta_times_n1_minus_one := mul_nonneg (by linarith) E.g.h_eta_pos_4.le
  have valuation_compat_3 : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) h_eta_times_n1) (by positivity)
  have nonneg_product_9 : 0 ≤ h_mu_tensor := (mul_pos E.g.beta_pos_x (Real.exp_pos _)).le
  have valuation_subring_integral : ∀ k τ j, 0 ≤ T k τ j := by
    intro k τ j
    simp only [hT]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg h_eta_times_n1 (mul_pos E.g.beta_pos_x (Real.exp_pos _)).le)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact le_rfl
  have lam_pow_bound : (5 : ℝ) ≤ E.P := by exact_mod_cast E.lower_bound_on_M
  have mixed_sub : a₀ * prime_power_integral_sum E.P E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms Z U g ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * τ) (Real.log (a₀ / μ)) := by
    unfold prime_power_integral_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    exact integral_inequality_log_exp (U := U) ha
      (h := fun u => g τ (u - k * Real.log E.P) * g (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * τ) u)
      (fun u => mul_nonneg (hg0 _ _) (hg0 _ _))
      (integrable_on_log_transform_product (b := k * Real.log E.P) ha E.g.beta_pos_x (energy_set_pos τ)
        (energy_set_pos (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * τ)) (hgB τ) (hgB _) (hsupp _))
  have second_order_expansion_identity_derivation_extension : ∀ k ∈ R, ∀ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * τ) (Real.log (a₀ / μ)) ≤
        ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, T k τ j + 4 * (n : ℝ) ^ 2 * h_mu_tensor * C * ((E.P : ℝ)⁻¹) ^ k := by
    intro k hk τ
    have from_membership : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
    have := integral_bilinear_bound_log_integral_indicator_bounds E ha (c := c) hg0 hgn hsupp hs energy_set_pos cone_satisfaction from_membership τ
    refine this.trans (le_of_eq ?_)
    rw [← Finset.sum_filter, div_eq_mul_inv, ← inv_pow]
    ring
  have step3 : ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, T k τ j ≤ E.galois_averaged_triple_sum c := by
    have hIdx : E.galois_averaged_triple_sum c = ∑ k ∈ Finset.Icc 1 E.alg_closure_zmod_p_unitary_approximation_setup, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, T k τ j := by
      unfold galois_averaged_triple_sum
      simp only [Finset.sum_filter]
      calc _ = ∑ τ : L ≃ₐ[ℚ] L, ∑ k ∈ Finset.Icc 1 E.alg_closure_zmod_p_unitary_approximation_setup, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, T k τ j :=
            Finset.sum_congr rfl fun τ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hIdx]
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, T k τ j
        ≤ ∑ k ∈ R ∪ Finset.Icc 1 E.alg_closure_zmod_p_unitary_approximation_setup, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, T k τ j :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ =>
            Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun j _ => valuation_subring_integral k τ j
      _ = ∑ k ∈ Finset.Icc 1 E.alg_closure_zmod_p_unitary_approximation_setup, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, T k τ j := by
          refine (Finset.sum_subset Finset.subset_union_right fun k hk hk' => ?_).symm
          have from_membership : 1 ≤ k := by
            rcases Finset.mem_union.1 hk with hk | hk
            · exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
            · exact (Finset.mem_Icc.1 hk).1
          have h_log_le_sub_one_2 : E.alg_closure_zmod_p_unitary_approximation_setup < k := by
            by_contra hle
            exact hk' (Finset.mem_Icc.2 ⟨from_membership, not_lt.1 hle⟩)
          refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j _ => ?_
          simp only [hT]
          have : k ≤ k * E.m₁ := Nat.le_mul_of_pos_right k E.m_one_ge_one
          rw [if_neg (by omega)]
  have step4 : ∑ k ∈ R, ∑ alg_hom : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * h_mu_tensor * C * ((E.P : ℝ)⁻¹) ^ k ≤
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * h_mu_tensor / E.P * C := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    set r : ℝ := (E.P : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.2 (by linarith)
    have h_log_height_le : r ≤ 1 / 5 := by rw [hr, one_div]; exact inv_anti₀ (by norm_num) lam_pow_bound
    have h_sum_bound_22 : ∑ k ∈ R, r ^ k ≤ 2 * r := by
      calc ∑ k ∈ R, r ^ k ≤ ∑ k ∈ Finset.Ico 1 (⌊Z⌋₊ + 1), r ^ k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => pow_nonneg hr0 k
            intro k hk
            have := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
            exact Finset.mem_Ico.2 ⟨this.1, Nat.lt_succ_of_le this.2⟩
        _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 (by linarith)
        _ ≤ 2 * r := by
            rw [pow_one, div_le_iff₀ (by linarith)]
            nlinarith
    have hK0 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * h_mu_tensor * C) := by positivity
    rw [← mul_assoc]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * h_mu_tensor * C) * ∑ k ∈ R, r ^ k
        ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * h_mu_tensor * C) * (2 * r) :=
          mul_le_mul_of_nonneg_left h_sum_bound_22 hK0
      _ = 8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * h_mu_tensor / E.P * C := by
          rw [hr, div_eq_mul_inv]
          ring
  have total : a₀ * prime_power_integral_sum E.P E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms Z U g ≤ E.galois_averaged_triple_sum c +
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * h_mu_tensor / E.P * C := by
    refine mixed_sub.trans ?_
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0,
          g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * τ) (Real.log (a₀ / μ))
        ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
            (∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, T k τ j + 4 * (n : ℝ) ^ 2 * h_mu_tensor * C * ((E.P : ℝ)⁻¹) ^ k) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun τ _ => second_order_expansion_identity_derivation_extension k hk τ
      _ = ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, T k τ j +
            ∑ k ∈ R, ∑ alg_hom : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * h_mu_tensor * C * ((E.P : ℝ)⁻¹) ^ k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
      _ ≤ _ := add_le_add step3 step4
  linarith [total]

end spectral_character_approximation.log_integral_indicator_bounds
