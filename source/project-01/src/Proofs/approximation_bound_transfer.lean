import Proofs.minkowski_aux_polynomials
import Proofs.house_function_weighted_sum

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial house_function_norm_inequality

theorem prop_implication_g_proof : prop_implication_g_algebraic_number_theory_minkowski := by
  intro h_separation_4 F _ _ r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  obtain ⟨x, hx, hx12, hxh⟩ := h_separation_4 F r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have l_pos : low F r 0 = ⊤ := by simp [low]
    refine ⟨0, ⟨by simp [l_pos], by simp [l_pos], fun i _ => by simp [l_pos]⟩, ?_, ?_, fun i _ => ?_⟩ <;>
      simp only [Pi.zero_apply, house_zero_poly_house_function_norm_inequality] <;> positivity
  have hr : 1 ≤ r := by have := i₁.isLt; omega
  obtain ⟨a, hai⟩ : ∃ a : Fin r → F, ∀ j, a j = ((N.a j : 𝓞 F) : F) := ⟨_, fun j => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin r → MvPolynomial (Fin r) F,
      ∀ i, H i = map (algebraMap (𝓞 F) F) (N.h i) := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial (Fin r) F), I = Ideal.span (N.cons_derivations '' {i₁}ᶜ) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Ideal (MvPolynomial (Fin r) F), L = low F r m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → MvPolynomial (Fin r) F,
      ∀ j, δ j = X j - C (a j) * X i₁ - x j := ⟨_, fun j => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin r → Fin r → MvPolynomial (Fin r) F,
      ∀ i j, e i j = aeval x (pderiv j (H i)) := ⟨_, fun i j => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin r → MvPolynomial (Fin r) F,
      ∀ j, k j = X j - x j - C (a j) * x i₁ := ⟨_, fun j => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : MvPolynomial (Fin r) F, w = X i₁ - x i₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin r → MvPolynomial (Fin r) F,
      ∀ i, T i = δ i + ∑ j, e i j * δ j := ⟨_, fun i => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin r → MvPolynomial (Fin r) F,
      ∀ i, S i = C (a i) + ∑ j, e i j * C (a j) := ⟨_, fun i => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : MvPolynomial (Fin r) F, ε = ∑ j, e i₂ j * C (a j * (a i₂)⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : MvPolynomial (Fin r) F,
      u = C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin r → MvPolynomial (Fin r) F, ∀ i, q i = S i * u := ⟨_, fun i => rfl⟩
  have h_sum_eq_6 : ∀ i, N.cons_derivations i = (X i - C (a i) * X i₁) +
      aeval (fun j => X j - C (a j) * X i₁) (H i) := by
    intro i; rw [basis_map_eq_lifted N i, hH i]; simp only [hai]
  have delta_in_ideal : ∀ j, δ j ∈ I ⊔ L := by
    intro j; rw [hδ j, hI, hL, hai]; exact (hx j).2.2
  have transfer_prop_a : k i₂ = 0 := by
    rw [hk i₂, hai]; linear_combination (-1 : MvPolynomial (Fin r) F) * hx12
  have h_k_delta_bound_2 : ∀ j, δ j = k j - C (a j) * w := by
    intro j; rw [hδ j, hk j, hw]; ring
  have one_le_h : H i₁ = 0 := by rw [hH i₁, N.first.2, map_zero]
  have existence_special_eigenvector : (fun j => X j - C (a j) * X i₁) = x + δ := by
    funext j; rw [Pi.add_apply, hδ j]; ring
  have subordinate_pair_2 : ∀ i, i ≠ i₁ → N.cons_derivations i - T i ∈ I ^ 2 ⊔ L := by
    intro i hi
    have h1 : x i + aeval x (H i) ∈ L := by rw [hL, hH i]; exact hxh i hi
    have h2 : aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j ∈
        Ideal.span (Set.range δ) ^ 2 := by
      simp only [he]; exact aeval_taylor_remainder_in_ideal_sq (H i) x δ
    have h3 : Ideal.span (Set.range δ) ^ 2 ≤ I ^ 2 ⊔ L :=
      (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr delta_in_ideal)) 2).trans
        (ideal_sup_sq_le I L)
    have h4 : N.cons_derivations i - T i = (x i + aeval x (H i)) +
        (aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j) := by
      rw [h_sum_eq_6 i, existence_special_eigenvector, hT i, hδ i]; ring
    rw [h4]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h1) (h3 h2)
  have x_eq_phi_zero : ∀ j, x j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => zero_constant_coeff_in_irrelevant_ideal _ (hx j).2.1
  have h_coeff_vanishes_3 : ∀ i (μ : Fin r →₀ ℕ), μ.degree < 2 → (H i).coeff μ = 0 := by
    intro i μ hμ; rw [hH i, coeff_map, (N.truncation_degree_bound i).1 μ hμ]; simp
  have h_log_height_bound_10 : ∀ i (μ : Fin r →₀ ℕ), m ≤ μ.degree → (H i).coeff μ = 0 := by
    intro i μ hμ
    rw [hH i, coeff_map]
    by_contra kernel_nonzero
    have hmem : μ ∈ (N.h i).support := mem_support_iff.mpr (fun h0 => kernel_nonzero (by rw [h0, map_zero]))
    have h5 := le_totalDegree hmem
    have reduction_coordinate_height_dichotomy := (N.truncation_degree_bound i).2
    have h7 : μ.degree = μ.sum fun _ e => e := rfl
    omega
  have h_continuous_on : ∀ i μ, house ((H i).coeff μ) ≤ Real.exp β := by
    intro i μ; rw [hH i, coeff_map]; exact N.h_le i μ
  have heX : ∀ i j, e i j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    intro i j; rw [he i j]; exact aeval_preserves_irrelevant_ideal x x_eq_phi_zero _ (pderiv_low_degree_in_irrelevant_ideal _ (h_coeff_vanishes_3 i) j)
  have epsilon_in_span : ε ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    rw [hε]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (heX i₂ j)
  have neg_eps_mem : (-ε) ^ m ∈ L := by
    rw [hL]; exact Ideal.pow_mem_pow (neg_mem epsilon_in_span) m
  have main_implication_one_holds_number_theoretic_transfer : a i₂ ≠ 0 := by
    rw [hai]; exact nonzero_if_bounded_below_at_infinite_places _ (Real.exp A) (Real.exp_pos A) fun w => (N.place_bound_exp_a w).1
  have hS2 : S i₂ = C (a i₂) * (1 + ε) := by
    rw [hS i₂, hε, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← C_mul]
    congr 2
    rw [mul_left_comm, mul_inv_cancel₀ main_implication_one_holds_number_theoretic_transfer, mul_one]
  have cover_by_balls_2 : S i₂ * u = 1 - (-ε) ^ m := by
    rw [hS2, hu]
    have hC : C (a i₂) * C (a i₂)⁻¹ = (1 : MvPolynomial (Fin r) F) := by
      rw [← C_mul, mul_inv_cancel₀ main_implication_one_holds_number_theoretic_transfer, C_1]
    have hg := geom_sum_mul (-ε) m
    linear_combination ((1 + ε) * ∑ n ∈ Finset.range m, (-ε) ^ n) * hC - hg
  have factorial_degree_bound : ∀ i, T i = k i + ∑ j, e i j * k j - S i * w := by
    intro i
    have hsum : ∑ j, e i j * δ j = ∑ j, e i j * k j - (∑ j, e i j * C (a j)) * w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [h_k_delta_bound_2 j]; ring
    rw [hT i, hsum, hS i, h_k_delta_bound_2 i]; ring
  have h_sum_eq_2 : ∀ i, ∑ j, (e i j - q i * e i₂ j) * k j =
      ∑ j, e i j * k j - q i * ∑ j, e i₂ j * k j := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨Γ, h_gamma_exists, power_lower_bound, hΓ⟩ : ∃ Γ : Fin r → MvPolynomial (Fin r) F, Γ i₁ = x i₁ ∧ Γ i₂ = T i₂ ∧
      ∀ i, i ≠ i₁ → i ≠ i₂ → Γ i = k i + ∑ j, (e i j - q i * e i₂ j) * k j :=
    ⟨fun i => if i = i₁ then x i₁ else if i = i₂ then T i₂ else
      k i + ∑ j, (e i j - q i * e i₂ j) * k j, by simp, by simp [h12.symm],
      fun i h1 h2 => by simp [h1, h2]⟩
  have left_kernel_of_one_minus_eps : I ^ 2 ⊔ L ≤ I ^ 2 ⊔ Ideal.span {N.cons_derivations i₂} ⊔ L :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) ^ (r + 1) * Real.exp β * t := ⟨_, rfl⟩
  obtain ⟨flat_subproperty_from_valuation_separation, all_t_in_e, h_bound_g2_j, h_exp_ineq_2, beta_le_a, homogeneous_ideal_mem, exp_ineq_last⟩ := exp_inequalities_from_parameter_bound m r ℓ β A hm hr hℓ hβ hA
  rw [← ht] at flat_subproperty_from_valuation_separation all_t_in_e h_bound_g2_j h_exp_ineq_2
  rw [← hρ] at h_exp_ineq_2
  have height_of_finite_family_nonneg : 0 ≤ t := by rw [ht]; positivity
  have h_delta_bound_7 : 0 ≤ ρ := by rw [hρ]; positivity
  have h_e_eq_zero : 0 ≤ Real.exp ℓ := (Real.exp_pos ℓ).le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have exp_cancel : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_extra_37 : Real.exp A * t = 2 * Real.exp ℓ := by
    rw [ht, mul_left_comm, ← Real.exp_add, add_sub_cancel]
  have hxn : ∀ j, house_degree_weighted_sum ℓ (x j) ≤ t := fun j => by rw [ht]; exact (hx j).1
  have h_factor_nonzero_2 : ∀ j, house (a j) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · rw [hj, hai]; exact house_bound_from_places _ _ fun w => (N.place_bound_exp_a w).2
    · rw [hai]; exact (N.a_prime_bound j hj).trans (by linarith [Real.exp_pos A])
  have h_house_bound_6 : ∀ j, j ≠ i₂ → house (a j) ≤ Real.exp β := fun j hj => by
    rw [hai]; exact N.a_prime_bound j hj
  have hinv : house (a i₂)⁻¹ ≤ Real.exp (-A) := by
    rw [hai, Real.exp_neg]
    exact house_inv_le_inv _ _ (Real.exp_pos A) fun w => (N.place_bound_exp_a w).1
  have lift_zeros_mod_nilpotent : ∀ i j, house_degree_weighted_sum ℓ (e i j) ≤ ρ := by
    intro i j; rw [he i j, hρ]
    exact house_norm_pderiv_bounded_poly_le ℓ β t m x (H i) j height_of_finite_family_nonneg flat_subproperty_from_valuation_separation hxn (h_coeff_vanishes_3 i) (h_log_height_bound_10 i) (h_continuous_on i)
  have h_degree_bound_17 : ∀ j, house_degree_weighted_sum ℓ (δ j) ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by
    intro j; rw [hδ j]
    have h1 := house_sub_le ℓ (X j - C (a j) * X i₁) (x j)
    have h2 := house_sub_le ℓ (X j) (C (a j) * X i₁)
    have h3 := house_weight_mul_le_mul ℓ (C (a j)) (X i₁)
    rw [gauss_norm_X] at h2; rw [gauss_norm_C, gauss_norm_X] at h3
    have h4 := mul_le_mul_of_nonneg_right (h_factor_nonzero_2 j) h_e_eq_zero
    linarith [hxn j]
  have main_result_q_submodule_and_formal_series : ∀ j, house_degree_weighted_sum ℓ (k j) ≤ Real.exp ℓ + t + house (a j) * t := by
    intro j; rw [hk j]
    have h1 := house_sub_le ℓ (X j - x j) (C (a j) * x i₁)
    have h2 := house_sub_le ℓ (X j) (x j)
    have h3 := house_weight_mul_le_mul ℓ (C (a j)) (x i₁)
    rw [gauss_norm_X] at h2; rw [gauss_norm_C] at h3
    have h4 := mul_le_mul_of_nonneg_left (hxn i₁) (house_nonneg (a j))
    linarith [hxn j]
  have h_weighted_sum_bound_2 : ∀ j, house_degree_weighted_sum ℓ (k j) ≤ 8 * Real.exp ℓ := by
    intro j
    have h1 := mul_le_mul_of_nonneg_right (h_factor_nonzero_2 j) height_of_finite_family_nonneg
    have h2 : 3 * Real.exp A * t = 6 * Real.exp ℓ := by rw [mul_assoc, h_extra_37]; ring
    linarith [main_result_q_submodule_and_formal_series j]
  have h_house_sum_bound : house_degree_weighted_sum ℓ ε ≤ 3 * r * ρ := by
    rw [hε]
    have h : ∀ j, house_degree_weighted_sum ℓ (e i₂ j * C (a j * (a i₂)⁻¹)) ≤ ρ * 3 := by
      intro j
      refine (house_weight_mul_le_mul ℓ _ _).trans ?_
      rw [gauss_norm_C]
      have h1 : house (a j * (a i₂)⁻¹) ≤ 3 := by
        refine (house_mul_le _ _).trans ?_
        calc house (a j) * house (a i₂)⁻¹ ≤ (3 * Real.exp A) * Real.exp (-A) :=
              mul_le_mul (h_factor_nonzero_2 j) hinv (house_nonneg _) (by positivity)
          _ = 3 := by rw [mul_assoc, exp_cancel, mul_one]
      exact mul_le_mul (lift_zeros_mod_nilpotent i₂ j) h1 (house_nonneg _) h_delta_bound_7
    calc _ ≤ ∑ j : Fin r, ρ * 3 := (house_finsum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => h j)
      _ = 3 * r * ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_product_bound_5 : house_degree_weighted_sum ℓ u ≤ 2 * Real.exp (-A) := by
    rw [hu]
    have norm_nonneg_z : 0 ≤ house_degree_weighted_sum ℓ ε := house_nonneg_house_function_norm_inequality ℓ ε
    have coordinate_satisfies_H : house_degree_weighted_sum ℓ ε ≤ 1 / 2 := by linarith
    have hg : ∑ n ∈ Finset.range m, house_degree_weighted_sum ℓ ε ^ n ≤ 2 := by
      have h := geom_sum_mul (house_degree_weighted_sum ℓ ε) m
      have hs : 0 ≤ ∑ n ∈ Finset.range m, house_degree_weighted_sum ℓ ε ^ n :=
        Finset.sum_nonneg fun n _ => pow_nonneg norm_nonneg_z n
      have hp : 0 ≤ house_degree_weighted_sum ℓ ε ^ m := pow_nonneg norm_nonneg_z m
      nlinarith
    calc house_degree_weighted_sum ℓ (C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n)
        ≤ house_degree_weighted_sum ℓ (C (a i₂)⁻¹) * house_degree_weighted_sum ℓ (∑ n ∈ Finset.range m, (-ε) ^ n) :=
          house_weight_mul_le_mul ℓ _ _
      _ ≤ Real.exp (-A) * 2 := by
          rw [gauss_norm_C]
          refine mul_le_mul hinv ?_ (house_nonneg_house_function_norm_inequality ℓ _) (by positivity)
          refine (house_finsum_le ℓ _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hg)
          rw [← house_neg_house_function_polynomial_bounds ℓ ε]
          exact gauss_norm_pow ℓ _ n
      _ = 2 * Real.exp (-A) := by ring
  have hSn : ∀ i, i ≠ i₂ → house_degree_weighted_sum ℓ (S i) ≤ Real.exp β + r * ρ * (3 * Real.exp A) := by
    intro i hi; rw [hS i]
    have h1 := gauss_norm_triangle_ineq ℓ (C (a i)) (∑ j, e i j * C (a j))
    rw [gauss_norm_C] at h1
    have h2 : house_degree_weighted_sum ℓ (∑ j, e i j * C (a j)) ≤ ∑ j : Fin r, ρ * (3 * Real.exp A) :=
      (house_finsum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => (house_weight_mul_le_mul ℓ _ _).trans
        (by rw [gauss_norm_C]; exact mul_le_mul (lift_zeros_mod_nilpotent i j) (h_factor_nonzero_2 j) (house_nonneg _) h_delta_bound_7))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := h_house_bound_6 i hi
    linarith
  have ext_implies_cohomological_dimension_growth_bound : ∀ i, i ≠ i₂ → house_degree_weighted_sum ℓ (q i) ≤ 1 := by
    intro i hi; rw [hq i]
    have h1 := house_weight_mul_le_mul ℓ (S i) u
    have h2 := mul_le_mul (hSn i hi) h_product_bound_5 (house_nonneg_house_function_norm_inequality ℓ _) (by positivity)
    have h3 : (Real.exp β + r * ρ * (3 * Real.exp A)) * (2 * Real.exp (-A)) =
        2 * (Real.exp β * Real.exp (-A)) + 6 * (r * ρ) * (Real.exp A * Real.exp (-A)) := by ring
    rw [h3, exp_cancel] at h2
    linarith
  have nilpotent_approx_bound : house_degree_weighted_sum ℓ (T i₂) ≤ 8 * Real.exp (ℓ + A) := by
    rw [hT i₂]
    have h1 := gauss_norm_triangle_ineq ℓ (δ i₂) (∑ j, e i₂ j * δ j)
    have h2 : house_degree_weighted_sum ℓ (∑ j, e i₂ j * δ j) ≤
        ∑ j : Fin r, ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) :=
      (house_finsum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => (house_weight_mul_le_mul ℓ _ _).trans
        (mul_le_mul (lift_zeros_mod_nilpotent i₂ j) (h_degree_bound_17 j) (house_nonneg_house_function_norm_inequality ℓ _) h_delta_bound_7))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hD : Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t ≤ 4 * (Real.exp A * Real.exp ℓ) := by
      nlinarith [mul_le_mul_of_nonneg_right homogeneous_ideal_mem h_e_eq_zero]
    have hD0 : 0 ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by positivity
    have h3 : (r : ℝ) * (ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t)) ≤
        (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) := by
      have := mul_le_mul_of_nonneg_right h_exp_ineq_2 hD0
      nlinarith
    rw [Real.exp_add]
    linarith [h_degree_bound_17 i₂]
  have h_house_bound_4 : ∀ i, i ≠ i₁ → i ≠ i₂ → house_degree_weighted_sum ℓ (Γ i) ≤ 8 * Real.exp ℓ := by
    intro i hi1 norm_inv_two_i_complex_le_one
    rw [hΓ i hi1 norm_inv_two_i_complex_le_one]
    have h1 := gauss_norm_triangle_ineq ℓ (k i) (∑ j, (e i j - q i * e i₂ j) * k j)
    have hc : ∀ j, house_degree_weighted_sum ℓ (e i j - q i * e i₂ j) ≤ 2 * ρ := by
      intro j
      have h4 := house_sub_le ℓ (e i j) (q i * e i₂ j)
      have h5 := house_weight_mul_le_mul ℓ (q i) (e i₂ j)
      have reduction_coordinate_height_dichotomy := mul_le_mul (ext_implies_cohomological_dimension_growth_bound i norm_inv_two_i_complex_le_one) (lift_zeros_mod_nilpotent i₂ j) (house_nonneg_house_function_norm_inequality ℓ _) zero_le_one
      linarith [lift_zeros_mod_nilpotent i j]
    have h2 : house_degree_weighted_sum ℓ (∑ j, (e i j - q i * e i₂ j) * k j) ≤
        ∑ j : Fin r, 2 * ρ * (8 * Real.exp ℓ) :=
      (house_finsum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => (house_weight_mul_le_mul ℓ _ _).trans
        (mul_le_mul (hc j) (h_weighted_sum_bound_2 j) (house_nonneg_house_function_norm_inequality ℓ _) (by positivity)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := main_result_q_submodule_and_formal_series i
    have h4 := mul_le_mul_of_nonneg_right (h_house_bound_6 i norm_inv_two_i_complex_le_one) height_of_finite_family_nonneg
    have h5 : (r : ℝ) * (2 * ρ * (8 * Real.exp ℓ)) ≤ Real.exp ℓ := by
      have := mul_le_mul_of_nonneg_right h_exp_ineq_2 h_e_eq_zero
      nlinarith
    linarith
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ _
    rw [← hI, ← hL]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h : Γ i₁ - N.cons_derivations i₁ = -δ i₁ := by
        rw [h_gamma_exists, h_sum_eq_6 i₁, one_le_h, map_zero, add_zero, hδ i₁]; ring
      rw [h]; exact neg_mem (delta_in_ideal i₁)
    · rw [power_lower_bound, ← neg_sub]; exact neg_mem (subordinate_pair_2 i₂ h12.symm)
    · by_cases norm_inv_two_i_complex_le_one : i = i₂
      · rw [norm_inv_two_i_complex_le_one, power_lower_bound, ← neg_sub]; exact left_kernel_of_one_minus_eps (neg_mem (subordinate_pair_2 i₂ h12.symm))
      · have hq' : S i - q i * S i₂ = S i * (-ε) ^ m := by
          rw [hq i, mul_assoc, mul_comm u, cover_by_balls_2]; ring
        have fiber_product_construction : Γ i - N.cons_derivations i = -(N.cons_derivations i - T i) + q i * (N.cons_derivations i₂ - T i₂) - q i * N.cons_derivations i₂ +
            (S i * (-ε) ^ m) * w := by
          rw [hΓ i hi norm_inv_two_i_complex_le_one, h_sum_eq_2 i]
          linear_combination (-1 : MvPolynomial (Fin r) F) * factorial_degree_bound i + q i * factorial_degree_bound i₂ + q i * transfer_prop_a +
            w * hq'
        rw [fiber_product_construction]
        refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (left_kernel_of_one_minus_eps (neg_mem (subordinate_pair_2 i hi)))
          (left_kernel_of_one_minus_eps (Ideal.mul_mem_left _ _ (subordinate_pair_2 i₂ h12.symm)))) (Ideal.mem_sup_left
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))))
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ neg_eps_mem)))
  · rw [h_gamma_exists]; linarith [hxn i₁]
  · rw [power_lower_bound]; exact nilpotent_approx_bound
  · intro i hi
    by_cases hi1 : i = i₁
    · rw [hi1, h_gamma_exists]; linarith [hxn i₁]
    · exact h_house_bound_4 i hi1 hi


end bounded_height_framework_2.algebraic_number_theory_minkowski
