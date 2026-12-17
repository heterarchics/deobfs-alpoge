import Proofs.field_jacobian_criterion
import Proofs.norm_and_ideal_bounds

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.height_bound_implications.shift_invariance_bounds
open height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer independent_pair_structure germ_implicit_function unit_criterion_property)
open Fintype (card)

open bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main.ideal_scaling_transfer bounded_height_framework.V.number_field_p_adic_transfer.finsupp_weight_filtration in
theorem main_hypothesis_bundle_holds_field_jacobian_criterion_main : main_theorem_hypothesis_bundle_field_jacobian_criterion_main := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    h_imp h_main_result_11 h_sum_pow_bound h_polynomial_bound hquot hB' hBB' term_zvbtcm hkk' h_sq_le_3 mul_le_mul_right_8 h_card_bound_2 shift_deriv_last h_delta_bound_4 rho_cont_diff rho_le_rho_prime nj_rho_le_delta
  classical
  have house := bounded_height_framework.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3
  intro F _ _ J c t ϑ a b h_sq_bound_2 hI hc h_norm_sq_nonneg h_threshold_pos hD bounded_integral_power_and_root hβ hfin hinf horder
  have hs1 : 1 ≤ height_bound_threshold B' F := ((scale F).2 B').1
  have hfE : height_bound_constant_def F ≤ height_bound_threshold B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : height_bound_threshold B F ≤ height_bound_threshold B' F := ((scale F).2 B).2.2 _ hBB'
  have j_squared_eq_neg_one : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_delta_bound_4.le (not_lt.mp h)
    linarith only [this, h_sq_bound_2, hs1]
  have h_prod_le_j : ρ * J ≤ J := mul_le_of_le_one_left j_squared_eq_neg_one.le rho_cont_diff
  have hJ1 : 1 ≤ J := by linarith only [h_prod_le_j, h_sq_bound_2, hs1]
  have height_bound_le_product : height_bound_constant_def F ≤ ρ * J := hfE.trans h_sq_bound_2
  have height_bound_le_j : height_bound_constant_def F ≤ J := height_bound_le_product.trans h_prod_le_j
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have transition_matrix_existence : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have gamma_bound : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast h_card_bound_2
  have h_reduction_bound : (N : ℝ) ≤ k' := by exact_mod_cast h_sq_le_3
  have h_min_le_left : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [rho_le_rho_prime, this]
  have h_inv_km_le : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ transition_matrix_existence two_pos]
    nlinarith only [shift_deriv_last]
  obtain ⟨hz, quot_bound⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans h_prod_le_j) h_norm_sq_nonneg h_threshold_pos
  have h_bound_23 : ∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D ≠ 0 ∧
      ht (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, quot_bound f⟩
  obtain ⟨unit_shift_by_nonunit_stays_in_O, point_y_coordinate, h_witness_53, denominator_property, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, opaque_satisfies_relation_at_tau, h_degree_bound_3, denom_transfer, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => h_norm_sq_nonneg l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_nonvanishing_2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * height_bound_constant_def F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right rho_le_rho_prime j_squared_eq_neg_one.le
    nlinarith only [hSc, height_bound_le_product, this]
  have sum_height_bound : ∑ g ∈ Finset.univ, ht (c g) + 2 * height_bound_constant_def F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right gamma_bound j_squared_eq_neg_one.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left h_prod_le_j (Nat.cast_nonneg _)
    nlinarith only [hSc, height_bound_le_j, h1, h2]
  have h_teichmuller_zero : ∑ l ∈ Finset.univ, ht (t l) + 2 * height_bound_constant_def F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right mul_le_mul_right_8 j_squared_eq_neg_one.le
    nlinarith only [hSt, height_bound_le_j, this]
  obtain ⟨nn, ww, indexed_scalar_family, gg, U, M, μ, h_main_6, obtain_second_component_2, norm_sq_bound, hyg, h_10, fiber_product, h_bound_29, obtain_witness_2, omega1_relation, h_last_11, obtain_component_2, hS0, fiber_product_construction,
      hnorm⟩ :=
    h_sum_pow_bound F J (fun f i => poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D)
      (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) a b height_bound_le_j hz h_bound_23 hfin hinf
  obtain ⟨pair_zero_eq_encode_decode_state, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have log_house_nonneg_2 : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => ((house F).2 x 0).2.2.2.1
  have h_nonneg_4 : 0 ≤ h_main_6 := (log_house_nonneg_2 _).trans (norm_sq_bound pair_zero_eq_encode_decode_state true).2.1
  let x : independent_pair_structure (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt opaque_satisfies_relation_at_tau)
    (Sum.elim (fun q => if q.2 = 2 then indexed_scalar_family q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : germ_implicit_function ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let off_diagonal_block : independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim unit_shift_by_nonunit_stays_in_O point_y_coordinate
  let τ : independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then obtain_second_component_2 / J else if q.2 = 3 then (k' : ℝ) else h_main_6 / J)
        (fun j => if j = 0 then (k' : ℝ) else log_house M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => h_main_6 / J)
  have hxd : ∀ f s, x (independent_pair_structure.mk_n_pair f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = indexed_scalar_family f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (specialization_transfer_preservation_polynomial_evaluation_and_n l (Finset.mem_univ _)).1) bounded_integral_power_and_root
  dsimp only at hP
  obtain ⟨h_first_component_4, -, h_p_witness⟩ := hP
  have h_tau_2 := fun j s => bilinear_form_expansion_height_multivariate_poly_evaluation_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (ring_hom_from_pq c t 𝒜.D) (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f true)) ^ (n * k) /
        (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) =
      ∑ f, (indexed_scalar_family f : F) * nn f true ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have det_diophantine : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f false)) ^ (n * k) /
        (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have H_product_rule : ∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have kernel_nonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_first_component_4.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_witness_53)
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_degree_bound_3)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (kernel_nonzero (norm_sq_bound f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_bound_29)
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero omega1_relation)
    · rw [h_tau_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero H_product_rule hS0)
  have hden : algebraMap (𝓞 F) F (ring_hom_from_pq c' x den) =
      ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    split_eval_commutes_algebra_map _ _ _
  have hrel := (h_p_witness hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change ring_hom_from_pq c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D) := ((norm_sq_bound f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_tau_2, h_tau_2, hS, det_diophantine]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f)) * fiber_product_construction⟩
  have h_seminorm_le : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right h_reduction_bound j_squared_eq_neg_one.le
  have existence_special_eigenvector : solution_size_constraints den num k' B ρ' J c' off_diagonal_block τ unit_shift_by_nonunit_stays_in_O := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (h_sq_bound_2.trans (mul_le_mul_of_nonneg_right h_min_le_left j_squared_eq_neg_one.le))
    · intro o
      cases o with
      | none => exact denominator_property.trans h_nonvanishing_2
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_nonvanishing_2
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨denom_transfer.trans h_teichmuller_zero, le_rfl⟩
        | some l => exact ⟨(specialization_transfer_preservation_polynomial_evaluation_and_n l (Finset.mem_univ _)).2.trans h_teichmuller_zero, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change log_house (nn f false) ≤ h_main_6 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f false).2.1
          · change h_main_6 / J ≤ k'
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_10.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house (nn f true) ≤ h_main_6 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f true).2.1
          · change h_main_6 / J ≤ k'
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_10.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house (indexed_scalar_family f) ≤ obtain_second_component_2 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (hyg f).1
          · change obtain_second_component_2 / J ≤ k'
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
            exact (h_last_11.trans (mul_le_mul_of_nonneg_left height_bound_le_j (Nat.cast_nonneg N))).trans h_seminorm_le
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change log_house μ ≤ k' * J
          exact obtain_component_2.trans h_seminorm_le
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change log_house (ww f s i) ≤ h_main_6 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact ((norm_sq_bound f s).2.2 i).2
          · change h_main_6 / J ≤ k'
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_10.trans h_seminorm_le
    · intro h0
      have k_nonneg : ring_hom_from_pq c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, k_nonneg, map_zero])
    · intro l
      change ring_hom_from_pq c' x den * w' l = ring_hom_from_pq c' x (num l)
      apply inj
      rw [map_mul, hden, split_eval_commutes_algebra_map]
      exact hrel l
    · exact ⟨h_witness_53, (norm_le_sup_norm unit_shift_by_nonunit_stays_in_O).trans (denominator_property.trans sum_height_bound)⟩
  have log_sum_bound_2 : 0 ≤ log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J) := by
    have := log_house_nonneg_2 M
    have := (log_house_nonneg_2 _).trans (hyg pair_zero_eq_encode_decode_state).1
    positivity
  have h_log_bound_24 : (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J) + 1 / k') * J ≤
      local_height_weight (off_diagonal_block (.inl (.inr (.inr 0)))) := by
    change _ ≤ local_height_weight U
    have expand : (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J) + 1 / k') * J =
        log_house M + (obtain_second_component_2 + ((n * k : ℕ) : ℝ) * h_main_6) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have specialized_chart_implication : δ * J ≤
        logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ moller_character_formula]; linarith only [horder]
    have h_a : (N : ℝ) * height_bound_constant_def F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left height_bound_le_product (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right nj_rho_le_delta j_squared_eq_neg_one.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_inv_km_le j_squared_eq_neg_one.le
    nlinarith only [hnorm, specialized_chart_implication, h_last_11, h_a, h_c, h_e]
  have weighted_monomial_function : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k' < p → IsUnit (s unit_shift_by_nonunit_stays_in_O) →
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) independent_pair_structure.embed_option_sigma
        (.inr (.inr 0)) τ (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J)) e k' := by
    intro p _ s hp hsN
    have hu : s unit_shift_by_nonunit_stays_in_O * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_t_mem_invariant := ideal_membership_preserved_under_scaling hI unit_shift_by_nonunit_stays_in_O point_y_coordinate (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := h_imp p (by omega) _ h_t_mem_invariant
    have s_comp_c_eq : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (point_y_coordinate g)) := fun g => by
      change s (point_y_coordinate g) = s unit_shift_by_nonunit_stays_in_O * (↑hsN.unit⁻¹ * s (point_y_coordinate g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (independent_pair_structure.mk_n_pair f true)) ≤ h_main_6 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ obtain_second_component_2 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_main_6 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact h_main_result_11 ⟨pair_zero_eq_encode_decode_state⟩ p (s ∘ c') _ s_comp_c_eq himp τ (h_main_6 / J) (obtain_second_component_2 / J) (div_nonneg h_nonneg_4 j_squared_eq_neg_one.le) hτ k' term_zvbtcm
  have group_convolution_form := h_polynomial_bound F J _ c' off_diagonal_block τ unit_shift_by_nonunit_stays_in_O existence_special_eigenvector log_sum_bound_2 h_log_bound_24 weighted_monomial_function
  exact diophantine_approximation_transfer_height_multivariate_poly_evaluation_bounds house _ mt h_degree_bound_3 (fun l => opaque_satisfies_relation_at_tau (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (specialization_transfer_preservation_polynomial_evaluation_and_n (.inl l) (Finset.mem_univ _)).1) group_convolution_form

end bounded_height_framework.field_jacobian_criterion_main
