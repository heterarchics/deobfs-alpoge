import Proofs.diophantine_growth_bound
import Proofs.ideal_transfer_approximation

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.height_bound_implications.shift_invariance_bounds
open height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer independent_pair_structure non_indep_bounded_is_small unit_criterion_prop)
open Fintype (card)

open bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main.ideal_scaling_transfer bounded_height_framework.V.number_field_p_adic_transfer.finsupp_weight_filtration in
theorem main_hypothesis_bundle_holds_field_jacobian_criterion_main : main_diophantine_approximation_result_field_jacobian_criterion_main := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    h_imp h_main_result_8 h_sum_pow_bound h_polynomial_bound hquot hB' hBB' term_fmcvfm hkk' h_sq_le_3 mul_le_mul_right_7 h_card_bound_2 shift_deriv_last h_delta_bound_2 rho_cont_diff rho_le_rho_prime nj_rho_le_delta
  classical
  have house := bounded_height_framework.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3
  intro F _ _ J c t ϑ a b h_sq_bound_2 hI hc h_norm_sq_nonneg h_threshold_pos hD bounded_integral_power_and_root hβ hfin hinf horder
  have hs1 : 1 ≤ height_bound_function_number_field_height_approximation B' F := ((scale F).2 B').1
  have hfE : height_offset F ≤ height_bound_function_number_field_height_approximation B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : height_bound_function_number_field_height_approximation B F ≤ height_bound_function_number_field_height_approximation B' F := ((scale F).2 B).2.2 _ hBB'
  have j_squared_eq_neg_one : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_delta_bound_2.le (not_lt.mp h)
    linarith only [this, h_sq_bound_2, hs1]
  have h_prod_le_j : ρ * J ≤ J := mul_le_of_le_one_left j_squared_eq_neg_one.le rho_cont_diff
  have hJ1 : 1 ≤ J := by linarith only [h_prod_le_j, h_sq_bound_2, hs1]
  have height_bound_le_product : height_offset F ≤ ρ * J := hfE.trans h_sq_bound_2
  have height_bound_le_j : height_offset F ≤ J := height_bound_le_product.trans h_prod_le_j
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have transition_matrix_existence : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have gamma_bound_2 : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast h_card_bound_2
  have h_reduction_bound : (N : ℝ) ≤ k' := by exact_mod_cast h_sq_le_3
  have h_min_le_left : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [rho_le_rho_prime, this]
  have h_inv_km_le : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ transition_matrix_existence two_pos]
    nlinarith only [shift_deriv_last]
  obtain ⟨hz, quot_bound⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans h_prod_le_j) h_norm_sq_nonneg h_threshold_pos
  have h_bound_12 : ∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D ≠ 0 ∧
      ht (poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, quot_bound f⟩
  obtain ⟨int_matrix_to_complex_matrix, point_y_coordinate, h_witness_32, denominator_property, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, opaque_satisfies_relation_at_tau, h_degree_bound, denom_transfer, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => h_norm_sq_nonneg l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_nonvanishing : ∑ g ∈ Finset.univ, ht (c g) + 2 * height_offset F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right rho_le_rho_prime j_squared_eq_neg_one.le
    nlinarith only [hSc, height_bound_le_product, this]
  have sum_height_bound : ∑ g ∈ Finset.univ, ht (c g) + 2 * height_offset F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right gamma_bound_2 j_squared_eq_neg_one.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left h_prod_le_j (Nat.cast_nonneg _)
    nlinarith only [hSc, height_bound_le_j, h1, h2]
  have h_teichmuller_zero : ∑ l ∈ Finset.univ, ht (t l) + 2 * height_offset F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right mul_le_mul_right_7 j_squared_eq_neg_one.le
    nlinarith only [hSt, height_bound_le_j, this]
  obtain ⟨nn, ww, indexed_scalar_family, gg, U, M, μ, h_main_3, obtain_second_component, norm_sq_bound, hyg, h_7, fiber_product, h_bound_16, obtain_witness_2, omega1_relation, h_last_3, obtain_component_2, hS0, fiber_product_construction,
      hnorm⟩ :=
    h_sum_pow_bound F J (fun f i => poly_eval_via_split_hom c t ϑ (𝒜.z f i) / eval_split_vars_hom c t 𝒜.D)
      (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D) a b height_bound_le_j hz h_bound_12 hfin hinf
  obtain ⟨pair_zero_eq_encode_decode_state, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have log_house_nonneg : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => ((house F).2 x 0).2.2.2.1
  have h_nonneg : 0 ≤ h_main_3 := (log_house_nonneg _).trans (norm_sq_bound pair_zero_eq_encode_decode_state true).2.1
  let x : independent_pair_structure (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt opaque_satisfies_relation_at_tau)
    (Sum.elim (fun q => if q.2 = 2 then indexed_scalar_family q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : non_indep_bounded_is_small ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let off_diagonal_block : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim int_matrix_to_complex_matrix point_y_coordinate
  let τ : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then obtain_second_component / J else if q.2 = 3 then (k' : ℝ) else h_main_3 / J)
        (fun j => if j = 0 then (k' : ℝ) else log_house M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => h_main_3 / J)
  have hxd : ∀ f s, x (independent_pair_structure.pair_with_bool f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = indexed_scalar_family f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (specialization_transfer_preservation_polynomial_evaluation_and_n l (Finset.mem_univ _)).1) bounded_integral_power_and_root
  dsimp only at hP
  obtain ⟨h_first_component_2, -, h_p_witness⟩ := hP
  have h_tau := fun j s => product_sum_identity_with_invariants (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (eval_split_vars_hom c t 𝒜.D) (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (independent_pair_structure.pair_with_bool f true)) ^ (n * k) /
        (poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D) =
      ∑ f, (indexed_scalar_family f : F) * nn f true ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have det_diophantine : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (independent_pair_structure.pair_with_bool f false)) ^ (n * k) /
        (poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have H_product_rule : ∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have kernel_nonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (eval_split_vars_hom (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_first_component_2.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_witness_32)
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_degree_bound)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (kernel_nonzero (norm_sq_bound f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_bound_16)
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero omega1_relation)
    · rw [h_tau, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero H_product_rule hS0)
  have hden : algebraMap (𝓞 F) F (eval_split_vars_hom c' x den) =
      eval_split_vars_hom (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebra_map_commutes_with_evaluation_height_multivariate_poly_evaluation_bounds _ _ _
  have hrel := (h_p_witness hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change eval_split_vars_hom c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / eval_split_vars_hom c t 𝒜.D) := ((norm_sq_bound f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_tau, h_tau, hS, det_diophantine]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f)) * fiber_product_construction⟩
  have h_seminorm_le : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right h_reduction_bound j_squared_eq_neg_one.le
  have existence_special_eigenvector : solution_structure_number_field_height_approximation den num k' B ρ' J c' off_diagonal_block τ int_matrix_to_complex_matrix := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (h_sq_bound_2.trans (mul_le_mul_of_nonneg_right h_min_le_left j_squared_eq_neg_one.le))
    · intro o
      cases o with
      | none => exact denominator_property.trans h_nonvanishing
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_nonvanishing
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨denom_transfer.trans h_teichmuller_zero, le_rfl⟩
        | some l => exact ⟨(specialization_transfer_preservation_polynomial_evaluation_and_n l (Finset.mem_univ _)).2.trans h_teichmuller_zero, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change log_house (nn f false) ≤ h_main_3 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f false).2.1
          · change h_main_3 / J ≤ k'
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_7.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house (nn f true) ≤ h_main_3 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f true).2.1
          · change h_main_3 / J ≤ k'
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_7.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house (indexed_scalar_family f) ≤ obtain_second_component / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (hyg f).1
          · change obtain_second_component / J ≤ k'
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact fiber_product.trans h_seminorm_le
        · refine ⟨?_, le_rfl⟩
          change log_house (gg f) ≤ k' * J
          exact (hyg f).2.trans h_seminorm_le
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change log_house U ≤ k' * J
          exact obtain_witness_2.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house M ≤ log_house M / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
          · change log_house M / J ≤ k'
            rw [div_le_iff₀ j_squared_eq_neg_one]
            exact (h_last_3.trans (mul_le_mul_of_nonneg_left height_bound_le_j (Nat.cast_nonneg N))).trans h_seminorm_le
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change log_house μ ≤ k' * J
          exact obtain_component_2.trans h_seminorm_le
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change log_house (ww f s i) ≤ h_main_3 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact ((norm_sq_bound f s).2.2 i).2
          · change h_main_3 / J ≤ k'
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_7.trans h_seminorm_le
    · intro h0
      have k_nonneg_2 : eval_split_vars_hom c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, k_nonneg_2, map_zero])
    · intro l
      change eval_split_vars_hom c' x den * w' l = eval_split_vars_hom c' x (num l)
      apply inj
      rw [map_mul, hden, algebra_map_commutes_with_evaluation_height_multivariate_poly_evaluation_bounds]
      exact hrel l
    · exact ⟨h_witness_32, (norm_le_sup_norm int_matrix_to_complex_matrix).trans (denominator_property.trans sum_height_bound)⟩
  have log_sum_bound_2 : 0 ≤ log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_3 / J) := by
    have := log_house_nonneg M
    have := (log_house_nonneg _).trans (hyg pair_zero_eq_encode_decode_state).1
    positivity
  have h_log_bound_12 : (log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_3 / J) + 1 / k') * J ≤
      normalized_norm (off_diagonal_block (.inl (.inr (.inr 0)))) := by
    change _ ≤ normalized_norm U
    have expand : (log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_3 / J) + 1 / k') * J =
        log_house M + (obtain_second_component + ((n * k : ℕ) : ℝ) * h_main_3) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have specialized_chart_implication : δ * J ≤
        log_absolute_value_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ moller_character_formula]; linarith only [horder]
    have h_a : (N : ℝ) * height_offset F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left height_bound_le_product (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right nj_rho_le_delta j_squared_eq_neg_one.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_inv_km_le j_squared_eq_neg_one.le
    nlinarith only [hnorm, specialized_chart_implication, h_last_3, h_a, h_c, h_e]
  have weighted_monomial_function : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k' < p → IsUnit (s int_matrix_to_complex_matrix) →
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) independent_pair_structure.embed_option_sigma
        (.inr (.inr 0)) τ (log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_3 / J)) e k' := by
    intro p _ s hp hsN
    have hu : s int_matrix_to_complex_matrix * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_t_mem_invariant := ideal_pointwise_unit_transfer hI int_matrix_to_complex_matrix point_y_coordinate (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := h_imp p (by omega) _ h_t_mem_invariant
    have s_comp_c_eq : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (point_y_coordinate g)) := fun g => by
      change s (point_y_coordinate g) = s int_matrix_to_complex_matrix * (↑hsN.unit⁻¹ * s (point_y_coordinate g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (independent_pair_structure.pair_with_bool f true)) ≤ h_main_3 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ obtain_second_component / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_main_3 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact h_main_result_8 ⟨pair_zero_eq_encode_decode_state⟩ p (s ∘ c') _ s_comp_c_eq himp τ (h_main_3 / J) (obtain_second_component / J) (div_nonneg h_nonneg j_squared_eq_neg_one.le) hτ k' term_fmcvfm
  have group_convolution_form := h_polynomial_bound F J _ c' off_diagonal_block τ int_matrix_to_complex_matrix existence_special_eigenvector log_sum_bound_2 h_log_bound_12 weighted_monomial_function
  exact transfer_ratio_property house _ mt h_degree_bound (fun l => opaque_satisfies_relation_at_tau (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (specialization_transfer_preservation_polynomial_evaluation_and_n (.inl l) (Finset.mem_univ _)).1) group_convolution_form

end bounded_height_framework.field_jacobian_criterion_main

end

namespace bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.V.four_distinct_indices

section power_lift_condition
variable {M x y i j : ℕ}

private theorem nat_sum_power_bound (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem power_bound_product (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem pow_le_pow_of_le_mul (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end power_lift_condition

section step_finite_decomposition
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem g_dominates_b_under (hG : dominates_tower a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have lam_ge_hundred : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans lam_ge_hundred)
    _ ≤ G b := hG.2 b

private theorem iterate_grow_dominates_power (hG : dominates_tower a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact g_dominates_b_under hG hE hx

private theorem iterate_grow_monotone_number_field_approximation_and_witt_vectors (hG : dominates_tower a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => iterate_grow_dominates_power hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem iterate_bound_step_number_field_approximation_and_witt_vectors (hG : dominates_tower a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem g_upper_bound {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem succ_le_iterate_bound_pow1 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem iterate_bound_via_a {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem le_four_implies_le_pow2 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem eight_le_pow3_iterate {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end step_finite_decomposition

theorem growth_bound_condition_consequence : growth_function_bound := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : dominates_tower a G := hS.1
  have mono := iterate_grow_monotone_number_field_approximation_and_witt_vectors (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have transition_matrix_existence : k ≤ G^[0] s := hk
  have h_iterate_bound_7 : s + a ≤ G^[1] s :=
    iterate_grow_dominates_power hG 0 (by norm_num) (nat_sum_power_bound (by omega) (g_upper_bound hs0) (iterate_bound_via_a le_rfl))
  have h_iterate_bound_2 : s + n * k ≤ G^[1] s :=
    iterate_grow_dominates_power hG 0 (by norm_num) (nat_sum_power_bound (by omega) (g_upper_bound hs0)
      (power_bound_product (iterate_bound_via_a hn) (g_upper_bound transition_matrix_existence)))
  have iterate_bound_step : G (s + a) ≤ G^[2] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG h_iterate_bound_7
  have h_iterate_bound_3 : G (s + n * k) ≤ G^[2] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG h_iterate_bound_2
  have h_iterate_bound_8 : s + a ≤ G^[2] s := h_iterate_bound_7.trans (mono (by norm_num))
  have transfer_prop_a : k ≤ G^[2] s := transition_matrix_existence.trans (mono (by norm_num))
  have etale_lifting : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := g_upper_bound (a := a) h_iterate_bound_8
  have h_succ_iterate_bound := succ_le_iterate_bound_pow1 (a := a) h_iterate_bound_8
  have section_map_morphism_pullback := g_upper_bound (a := a) iterate_bound_step
  have ta := power_bound_product section_map_morphism_pullback (pow_le_pow_of_le_mul h_succ_iterate_bound 2)
  have matrix_product_identity_implication := nat_sum_power_bound etale_lifting (nat_sum_power_bound etale_lifting p1 ta) (power_bound_product pS h_succ_iterate_bound)
  have cartan_element_bracket_action := nat_sum_power_bound etale_lifting (power_bound_product h_succ_iterate_bound matrix_product_identity_implication) ta
  have hq3 : V.algebraic_independence_bounding.matrix_word_data.ideal_scaling_transfer.height_bound_formula_height_bounds_evaluation G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    iterate_grow_dominates_power hG 2 (by norm_num) (nat_sum_power_bound etale_lifting (nat_sum_power_bound etale_lifting cartan_element_bracket_action pS)
      (power_bound_product (iterate_bound_via_a hn) (g_upper_bound transfer_prop_a)))
  have g_shift_bound : G (s + n * k) + (s + a) ≤ G^[3] s :=
    iterate_grow_dominates_power hG 2 (by norm_num) (nat_sum_power_bound etale_lifting (g_upper_bound h_iterate_bound_3) pS)
  have ideal_power_membership_2 : N ≤ G^[4] s := hN.trans (iterate_bound_step_number_field_approximation_and_witt_vectors hG hq3)
  have h_iterate_bound_5 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG g_shift_bound
  have h_iterate_bound : s + a ≤ G^[4] s := h_iterate_bound_7.trans (mono (by norm_num))
  have h_iterate_bound_4 : G (s + n * k) ≤ G^[4] s := h_iterate_bound_3.trans (mono (by norm_num))
  have h_matroid_closure : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have h_c_sq_bound : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have integrality_adjoint_kernel : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have succ_le_iterate_pow1 := succ_le_iterate_bound_pow1 (a := a) h_iterate_bound
  have rank_bound_height_bound_monomial_system := g_upper_bound (a := a) ideal_power_membership_2
  have complex_expr : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    iterate_grow_dominates_power hG 4 (by norm_num) (nat_sum_power_bound integrality_adjoint_kernel (nat_sum_power_bound integrality_adjoint_kernel (nat_sum_power_bound integrality_adjoint_kernel
      (nat_sum_power_bound integrality_adjoint_kernel (g_upper_bound h_iterate_bound_5) rank_bound_height_bound_monomial_system) (pow_le_pow_of_le_mul succ_le_iterate_pow1 4)) (g_upper_bound h_iterate_bound_4))
      (power_bound_product eight_le_pow3_iterate (pow_le_pow_of_le_mul succ_le_iterate_pow1 2)))
  have bound_iterate : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    iterate_grow_dominates_power hG 4 (by norm_num) (nat_sum_power_bound integrality_adjoint_kernel (nat_sum_power_bound integrality_adjoint_kernel (nat_sum_power_bound integrality_adjoint_kernel (g_upper_bound h_c_sq_bound)
      (le_four_implies_le_pow2 (by norm_num))) (power_bound_product (nat_sum_power_bound integrality_adjoint_kernel
        (power_bound_product (le_four_implies_le_pow2 (by norm_num)) rank_bound_height_bound_monomial_system) r1) (g_upper_bound h_matroid_closure))) r1)
  have h_iterate_bound_9 := iterate_bound_step_number_field_approximation_and_witt_vectors hG complex_expr
  have iterate_bound : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := bound_iterate.trans (mono (by norm_num))
  have h7 := iterate_grow_dominates_power hG 6 (by norm_num) (nat_sum_power_bound (by omega) (g_upper_bound h_iterate_bound_9) (g_upper_bound iterate_bound))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end bounded_height_framework.field_jacobian_criterion_main
