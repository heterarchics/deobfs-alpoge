module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private lemma eval_inl_formula (φ : ℂ ≃+* ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) :
    twisted_evaluation_map_gaussian_theta_transformations_2 φ σ ε τ z (Sum.inl (σ c)) = φ (theta_series_zero_linear_term M τ c) / ε c := by
  simp [twisted_evaluation_map_gaussian_theta_transformations_2]

private lemma eval_inr_formula (φ : ℂ ≃+* ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) :
    twisted_evaluation_map_gaussian_theta_transformations_2 φ σ ε τ z (Sum.inr (σ c)) = φ (theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) / ε c := by
  simp [twisted_evaluation_map_gaussian_theta_transformations_2]

private lemma nonempty_finset_x {T : Finset (derivation_rank_kernel_structure g M)}
    (hT : good_finset_gaussian_theta_transformations M T) : ∃ c, c ∈ T := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from
      fun _ => ⟨by norm_num, by norm_num⟩)
  exact ⟨c, hc⟩

private lemma eval_nonzero_on_finset {τ : Matrix (Fin g) (Fin g) ℂ}
    {T : Finset (derivation_rank_kernel_structure g M)} (h : eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T) ≠ 0)
    {c : derivation_rank_kernel_structure g M} (hc : c ∈ T) : theta_series_zero_linear_term M τ c ≠ 0 := by
  simp only [product_of_variables_gaussian_theta_transformations, map_prod, eval_X, eval_tau_at_c] at h
  exact Finset.prod_ne_zero_iff.mp h c hc

private lemma power_map_nonzero (aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : norm_and_identity_conditions) (hM : 0 < M) (k : ℕ)
    (c : derivation_rank_kernel_structure g M) : twisting_factor M k c ≠ 0 := fun h => by
  have := (aeval_homogeneous_scalar_mul_polynomial_kernel_quotient g M hM k).1 c
  rw [h, norm_zero] at this
  exact zero_ne_one this

private lemma eval_in_ring_of_class (hχ : nonvanishing_on_divisible_level)
    (hT : finset_preservation_under_sigma) (ratio_le_sum_cross : theta_nonvanishing_gaussian_theta_transformations_4) (aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : norm_and_identity_conditions) {M₁ : ℕ}
    (hB : ∀ M : ℕ, 0 < M → M₁ ∣ M → ∀ x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
        eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) →
      (∃ c : derivation_rank_kernel_structure g M, x (Sum.inr c) ≠ 0) → x ∈ parametric_solution_set g M)
    (hM : 0 < M) (h4 : 4 ∣ M) (h1 : M₁ ∣ M) (house_zero_eq_zero_house_function_and_theta_polynomials : vanishing_of_twisted_eval g M hM)
    (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (hσ : ∀ c, σ c = cone_element_scalar_mult hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ) (z : Fin g → ℂ) :
    twisted_evaluation_map_gaussian_theta_transformations_2 φ σ (twisting_factor M k) τ z ∈ parametric_solution_set g M := by
  obtain ⟨T₀, hT₀, kernel_nonzero⟩ := hχ g M hM h4 τ hτ
  refine hB M hM h1 _ (fun P hP => house_zero_eq_zero_house_function_and_theta_polynomials φ k hk hφ σ hσ τ hτ z P hP)
    ⟨T₀.map σ.toEmbedding, hT g M hM k h4 hk σ hσ T₀ hT₀, ?_⟩ ?_
  · simp only [product_of_variables_gaussian_theta_transformations, map_prod, eval_X, Finset.prod_map, Equiv.coe_toEmbedding,
      eval_inl_formula]
    exact Finset.prod_ne_zero_iff.mpr fun c hc =>
      div_ne_zero ((map_ne_zero φ).mpr (eval_nonzero_on_finset kernel_nonzero hc))
        (power_map_nonzero aeval_homogeneous_scalar_mul_polynomial_kernel_quotient hM k c)
  · have h2 : 2 ≤ M := Nat.le_of_dvd hM (dvd_trans (by norm_num) h4)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (ratio_le_sum_cross g M τ z h2 hτ)
    refine ⟨σ c, ?_⟩
    rw [eval_inr_formula]
    exact div_ne_zero ((map_ne_zero φ).mpr hc) (power_map_nonzero aeval_homogeneous_scalar_mul_polynomial_kernel_quotient hM k c)

theorem main_implication_proportional_twist_gaussian_theta_transformations_3 : main_implication_proportional_twist_gaussian_theta_transformations_2 := by
  intro hB hχ hT ratio_le_sum_cross h_c_prime_4 aeval_homogeneous_scalar_mul_polynomial_kernel_quotient g
  obtain ⟨M₁, hM₁, hB⟩ := hB g
  obtain ⟨M₂, hM₂, h_c_prime_4⟩ := h_c_prime_4 g
  refine ⟨Nat.lcm 4 (Nat.lcm M₁ M₂), Nat.lcm_pos (by norm_num) (Nat.lcm_pos hM₁ hM₂), ?_⟩
  intro M hM log_height_division_bound house_zero_eq_zero_house_function_and_theta_polynomials φ k hk hφ σ hσ τ hτ
  have h4 : 4 ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) log_height_division_bound
  have h1 : M₁ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) log_height_division_bound
  have h2 : M₂ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) log_height_division_bound
  have hmem := eval_in_ring_of_class hχ hT ratio_le_sum_cross aeval_homogeneous_scalar_mul_polynomial_kernel_quotient hB hM h4 h1 house_zero_eq_zero_house_function_and_theta_polynomials φ k hk hφ σ hσ
    τ hτ
  simp only [parametric_solution_set, Set.mem_ofPred_eq] at hmem
  choose power_series_map h_third_component_8 generator_map_basis_enumeration_generator_decomposition sf zeta_norm_bounds hxf using hmem
  have hε : ∀ c : derivation_rank_kernel_structure g M, twisting_factor M k c ≠ 0 := power_map_nonzero aeval_homogeneous_scalar_mul_polynomial_kernel_quotient hM k
  have hinl : ∀ z c, sf z * theta_series_zero_linear_term M (power_series_map z) (σ c) =
      φ (theta_series_zero_linear_term M τ c) / twisting_factor M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inl (σ c))
    simp only [eval_inl_formula, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      eval_tau_at_c] at this
    exact this.symm
  have hinr : ∀ z c, zeta_norm_bounds z * theta_series_with_shift_gaussian_theta_transformations_3 M (power_series_map z) (generator_map_basis_enumeration_generator_decomposition z) (σ c) =
      φ (theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) / twisting_factor M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inr (σ c))
    simp only [eval_inr_formula, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  obtain ⟨T₀, hT₀, kernel_nonzero⟩ := hχ g M hM h4 τ hτ
  obtain ⟨c₀, hc₀⟩ := nonempty_finset_x hT₀
  have hs : ∀ z, sf z ≠ 0 := fun z h => by
    have := hinl z c₀
    rw [h, zero_mul] at this
    exact div_ne_zero ((map_ne_zero φ).mpr (eval_nonzero_on_finset kernel_nonzero hc₀))
      (hε c₀) this.symm
  refine ⟨power_series_map 0, (sf 0)⁻¹, h_third_component_8 0, funext fun c => ?_, fun z => ?_⟩
  · have h0 := hinl 0 c
    rw [eq_div_iff (hε c)] at h0
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← h0]
    field_simp [hs 0]
  · have h_ideal_membership_6 : theta_proportional_gaussian_theta_transformations_2 M (power_series_map z) (power_series_map 0) := by
      refine ⟨sf z / sf 0, div_ne_zero (hs z) (hs 0), funext fun c => ?_⟩
      have h0 := hinl 0 (σ.symm c)
      have hz := hinl z (σ.symm c)
      rw [Equiv.apply_symm_apply] at h0 hz
      rw [← hz] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff (hs 0)]
      linear_combination h0
    obtain ⟨z', κ, hκ, log_height_div⟩ :=
      h_c_prime_4 M hM h2 (power_series_map z) (power_series_map 0) (h_third_component_8 z) (h_third_component_8 0) h_ideal_membership_6 (generator_map_basis_enumeration_generator_decomposition z)
    refine ⟨zeta_norm_bounds z / κ, z', funext fun c => ?_⟩
    have hp := congrFun log_height_div (σ c)
    simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul] at hp
    have hr := hinr z c
    rw [eq_div_iff (hε c)] at hr
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hp, ← hr]
    field_simp

end bounded_height_framework_2.gaussian_theta_transformations
