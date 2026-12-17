import Proofs.witt_frobenius_power

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)
open bounded_height_framework_2.height_bound_implications.Core (row_index)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

lemma witt_frobenius_filtration.coeff_power_membership_witt_vector (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : derivation_in_unit_ball p K (m + 1) w c u) (hu₁ : derivation_in_unit_ball p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      witt_filter_submodule p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := sl_condition p K (m + 1) η S w
  have h_coeff_mem := witt_frobenius_filtration.power_preserves_valuation sl_condition (m + 1) w (witt_frobenius_filtration.coeff_zero_pow_in_valuation sl_condition m c w hu) N
  have h_triple_bound_2 : (δ : S) ∈ witt_filter_submodule p K (m + 1) w 0 := by
    have := witt_frobenius_filtration.integers_in_valuation_set sl_condition (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ h_triple_bound_2 (witt_frobenius_filtration.coeff_zero_pow_in_valuation sl_condition m c w hu₁)
  have hrj := witt_frobenius_filtration.power_preserves_valuation sl_condition (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at h_coeff_mem
  refine hmono ?_ (hmul _ _ _ _ h_coeff_mem hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem main_result_30 : span_theorem_conditional := by
  intro sl_condition hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_set_eq_singleton hu1 ideal_restriction_norm_bound
    J left_kernel_of_one_minus_eps
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, map_cast_mul, hUx, -⟩ := h_set_eq_singleton
  obtain ⟨R, h_intro_var_76, hR⟩ := hT
  have h_delta_cases : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : derivation_in_unit_ball p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', h_bound_37⟩ := map_cast_mul
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (sl_condition p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set bounded_degree_property_approximation_growth_bounds := evaluated_lifted_polynomial p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with h_theta_zero_linear
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, h_theta_zero_linear]
    simp [Polynomial.eval_finset_sum, witt_frobenius_filtration.sum_zero_pow_range_eq_one (Nat.succ_pos B)]
  have key := witt_frobenius_filtration.ideal_quotient_evaluation_identity_witt_frobenius_filtration_2 (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ h_delta_cases
  have h_deg := witt_frobenius_filtration.coeff_zero_below_index_bound (Ideal.Quotient.eq.mp key) left_kernel_of_one_minus_eps
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at h_deg
  have hL := witt_frobenius_filtration.coeff_bound_in_submodule sl_condition (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF bounded_degree_property_approximation_growth_bounds J left_kernel_of_one_minus_eps ideal_restriction_norm_bound
    (witt_frobenius_filtration.coeff_power_membership_witt_vector sl_condition w u u₁ map_cast_mul.1 hu₁ h_delta_cases)
  have hW := witt_frobenius_filtration.coeff_membership_in_scaled_submodule (b := B) (D := D) (θ := θ) h_delta_cases R h_intro_var_76 u u' t y J
    (lt_of_le_of_lt (witt_frobenius_filtration.witt_degree_bound hΓ J) left_kernel_of_one_minus_eps)
  rw [h_deg] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * bounded_degree_property_approximation_growth_bounds.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) * (witt_frobenius_filtration.product_times_evaluation p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (witt_frobenius_filtration.product_times_evaluation p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff 0 ^ (N * p ^ m) * bounded_degree_property_approximation_growth_bounds.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((sl_condition p K (m + 1) _ S _).1 ?_ hW))) (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end bounded_height_framework_2.witt_vector_valuation_filtration
