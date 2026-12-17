import Proofs.number_field_height_structure
import Proofs.monomial_degree_bound

noncomputable section
namespace bounded_height_framework_2.F
open NumberField Module bounded_height_framework_2.number_field_data
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

theorem valuation_of_power_bound (x : ℤ) : ∀ n : ℕ, iterate_F_R (x ^ n) ≤ n * iterate_F_R x
  | 0 => by simp [iterate_F_R]
  | n + 1 => by
    rw [pow_succ]
    have h1 := log_height_mul_le_add_gaussian_theta_transformations_3 (x ^ n) x
    have h2 := valuation_of_power_bound x n
    push_cast
    linarith

theorem eq_log_abs_algebraic_height_and_house_bound (n : ℤ) (hn : n ≠ 0) : iterate_F_R n = Real.log |(n : ℝ)| := by
  unfold iterate_F_R
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem ex_lower_bound_algebraic_height_and_house_bound (r : ℕ) (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

set_option maxHeartbeats 1000000 in
theorem single_implication_prop_holds : hypothesis_implies_single_implication := by
  intro hL F _ _ r hr X R hB hh
  obtain ⟨hX, ha, hb, span_2, b_prime_anticommutes_with_a, local_pairing_log, term_ccrgxz, gcd, nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz, ⟨h_idempotent_comm, h_idempotent_prop, h_idempotent_comm_2⟩, ⟨uniform_quadratic_bound, h_quadratic_bound_2, h_quadratic_bound_4⟩, ⟨bound_integral_scaling, nonvanishing_or_specialization_dichotomy_result, h_remaining_result⟩,
    ⟨bundle_first_component, h_bound_100, h_b_third⟩, ⟨h_tuple_2, h_second_tuple_comp, second_triple⟩, log_m0_bound, house_bound_2⟩ := hB
  obtain ⟨hna, hnb, hnc, hsa, quadratic_form_bound_by_rank, omega1_relation⟩ := R.hn
  have lmul : ∀ x y : 𝓞 F, log_house (x * y) ≤ log_house x + log_house y := fun x y => (hL F x y).1
  have additive_rank_one_proportionality_and_smooth_section_extension : ∀ x y : 𝓞 F, log_house (x + y) ≤ max (log_house x) (log_house y) + 1 := fun x y => (hL F x y).2.1
  have neg_preserves_membership : ∀ x : 𝓞 F, log_house (-x) = log_house x := fun x => (hL F x 0).2.2.1
  have log_house_nonneg : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => (hL F x 0).2.2.2.1
  have prime_divides_exponent : ∀ x y : 𝓞 F, y ≠ 0 → log_house x ≤ log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * log_house y :=
    fun x y hy => (hL F x y).2.2.2.2.1 hy
  have h_log_bound_39 : ∀ x : 𝓞 F, x ≠ 0 → mean_log_abs_norm x ≤ (finrank ℚ F : ℝ) * log_house x :=
    fun x hx => ((hL F x x).2.2.2.2.2.1 hx).2
  have lint : ∀ n : ℤ, log_house (n : 𝓞 F) = iterate_F_R n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have lsub : ∀ x y : 𝓞 F, log_house (x - y) ≤ max (log_house x) (log_house y) + 1 := fun x y => by
    have := additive_rank_one_proportionality_and_smooth_section_extension x (-y)
    rw [neg_preserves_membership y, ← sub_eq_add_neg] at this
    exact this
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have complexification_tensor_lift_2 : 1 ≤ discr_log_bound_height_bound_monomial_system F := unit_lower_bound F
  have norm_inv_two_real_le_one : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE : ((dim_bound_b_combined (finrank ℚ F) : ℕ) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold dim_bound_b_combined; push_cast; ring
  have hcF : ((extended_degree_bound (finrank ℚ F) r : ℕ) : ℝ) =
      100 * (((dim_bound_b_combined (finrank ℚ F) : ℕ) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    unfold extended_degree_bound; push_cast; ring
  set L : ℝ := discr_log_bound_height_bound_monomial_system F with h_reg_cond
  set H : ℝ := diophantine_approximation_height_bounds.ht X with h_height_def_2
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((dim_bound_b_combined (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) * L := ⟨_, rfl⟩
  have moller_character_formula : 0 ≤ (finrank ℚ F : ℝ) := by linarith
  have l_pos : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have h_cubic_identity : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h_r_le_r_pow4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left h_cubic_identity hr0
      _ = r ^ 4 := by ring
  have h_r4_nonneg : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have h_poly_expr : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((finrank ℚ F : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc (finrank ℚ F : ℝ) + 1 = ((finrank ℚ F : ℝ) + 1) * 1 := by ring
      _ ≤ ((finrank ℚ F : ℝ) + 1) * ((finrank ℚ F : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((finrank ℚ F : ℝ) + 1) ^ 3 := by ring
  have fourier_parity : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (dim_bound_b_combined (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hQ : ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 = (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 + (r : ℝ) ^ 4 := by ring
  have h_nonneg_product_27 : 0 ≤ (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 := mul_nonneg moller_character_formula h_r4_nonneg
  have hrd : (r : ℝ) * (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) := mul_le_mul_of_nonneg_right h_r_le_r_pow4 moller_character_formula
  have tof : ∀ c : ℝ, c ≤ (dim_bound_b_combined (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 → c * L ≤ T := fun c hc => by
    rw [hT]; exact mul_le_mul_of_nonneg_right hc l_pos
  have h_convex_comb_3 : 1 * L ≤ T := tof 1 (by linarith)
  have finrank_le_t : (finrank ℚ F : ℝ) * L ≤ T := tof (finrank ℚ F : ℝ) (by linarith)
  have trace_linear_map_def : (r : ℝ) * L ≤ T := tof r (by linarith)
  have h_degree_bound_11 : (r : ℝ) * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have h_r_pow_four_l : (r : ℝ) ^ 4 * L ≤ T := tof _ (by linarith)
  have rank_bound : (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have h_degree_bound_57 : (dim_bound_b_combined (finrank ℚ F) : ℝ) * L ≤ T := tof (dim_bound_b_combined (finrank ℚ F) : ℝ) (by linarith)
  have tower_degree_lower_bound : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * L := le_mul_of_one_le_right moller_character_formula complexification_tensor_lift_2
  have t1 : 1 ≤ T := by linarith
  have h_dim_bound_9 : 3 * (finrank ℚ F : ℝ) + 1 ≤ 4 * T := by linarith
  have spec_condition_a : 0 ≤ T := by linarith
  have lam_ge_hundred : 100 * T ≤ H := by
    have : 100 * T = ((extended_degree_bound (finrank ℚ F) r : ℕ) : ℝ) * L := by rw [hcF, hT]; ring
    linarith
  have H0 : 0 ≤ H := by linarith
  have h_finrank_bound_2 : (finrank ℚ F : ℝ) * T ≤ (finrank ℚ F : ℝ) * H / 100 := by
    have := mul_le_mul_of_nonneg_left (show T ≤ H / 100 by linarith) moller_character_formula
    linarith [show (finrank ℚ F : ℝ) * (H / 100) = (finrank ℚ F : ℝ) * H / 100 by ring]
  have d_le_h : H ≤ (finrank ℚ F : ℝ) * H := le_mul_of_one_le_left H0 hd
  have h_rank_bound_3 : T ≤ (finrank ℚ F : ℝ) * T := le_mul_of_one_le_left spec_condition_a hd
  have moller_column_decomposition : 0 ≤ (finrank ℚ F : ℝ) - 1 := by linarith
  have moller_nonneg : 0 ≤ (finrank ℚ F : ℝ) * H := mul_nonneg moller_character_formula H0
  have h_nonneg_product_18 : 0 ≤ (finrank ℚ F : ℝ) * T := mul_nonneg moller_character_formula spec_condition_a
  have hla : log_house R.a ≤ H + 6 * T := by linarith
  have hlc : log_house R.c ≤ H + 6 * T := by linarith
  have hlb : log_house (R.c - R.a) ≤ H + 6 * T := by linarith
  have h_neg_vec_bound_7 : iterate_F_R R.M₀ ≤ 2 * T := by rw [eq_log_abs_algebraic_height_and_house_bound _ omega1_relation]; linarith
  have intertwining_pow : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (finrank ℚ F : ℝ) * L → iterate_F_R (s ^ r) ≤ T := fun s hs h1 => by
    have h2 := valuation_of_power_bound s r
    rw [eq_log_abs_algebraic_height_and_house_bound _ hs] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    linarith
  have h_negation_bound_2 : iterate_F_R (R.multi_index_sub_add_single ^ r) ≤ T := intertwining_pow _ hsa bundle_first_component
  have h_neg_vec_bound_3 : iterate_F_R (R.pointwise_subset_of_family_eq ^ r) ≤ T := intertwining_pow _ quadratic_form_bound_by_rank h_tuple_2
  have sum_of_coefficients : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L → iterate_F_R s ≤ T := fun s hs h1 => by
    rw [eq_log_abs_algebraic_height_and_house_bound _ hs]; linarith
  have h_leq_t : iterate_F_R R.nonarchimedean_valuation_sum_bound ≤ T := sum_of_coefficients _ hna h_idempotent_comm
  have h_negation_bound : iterate_F_R R.nb ≤ T := sum_of_coefficients _ hnb uniform_quadratic_bound
  have h_le_sum : iterate_F_R R.primrec_composition_preserves_relation ≤ T := sum_of_coefficients _ hnc bound_integral_scaling
  have pm := log_height_mul_le_add_gaussian_theta_transformations_3
  have h_neg_vec_bound_2 : iterate_F_R R.M₁ ≤ 5 * T := by
    unfold solution_constraints_structure.M₁
    have := pm (R.multi_index_sub_add_single ^ r * R.pointwise_subset_of_family_eq ^ r * R.nonarchimedean_valuation_sum_bound * R.nb) R.primrec_composition_preserves_relation
    have := pm (R.multi_index_sub_add_single ^ r * R.pointwise_subset_of_family_eq ^ r * R.nonarchimedean_valuation_sum_bound) R.nb
    have := pm (R.multi_index_sub_add_single ^ r * R.pointwise_subset_of_family_eq ^ r) R.nonarchimedean_valuation_sum_bound
    have := pm (R.multi_index_sub_add_single ^ r) (R.pointwise_subset_of_family_eq ^ r)
    linarith
  have h_neg_vec_bound_4 : iterate_F_R R.μ ≤ 7 * T := by
    unfold solution_constraints_structure.μ; have := pm R.M₀ R.M₁; linarith
  have mv_poly_zero_coeff : ∀ n : ℤ, n ≠ 0 → (n : 𝓞 F) ≠ 0 := fun n hn => Int.cast_ne_zero.mpr hn
  have a_prime_decomposition : (R.nonarchimedean_valuation_sum_bound : 𝓞 F) * R.a = R.U * R.a₂ := R.a_prime_decomposition
  have b_prime_decomposition : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.b_prime_decomposition
  have aeval_tower_composition_algebra_tower_analytic_eval : (R.primrec_composition_preserves_relation : 𝓞 F) * R.c = R.W * R.c₂ := R.aeval_tower_composition_algebra_tower_analytic_eval
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds
  have hc0 : R.c ≠ 0 := R.hc
  have hU : R.U ≠ 0 := fun h0 => mul_ne_zero (mv_poly_zero_coeff _ hna) ha (by rw [a_prime_decomposition, h0, zero_mul])
  have hV : R.V ≠ 0 := fun h0 => mul_ne_zero (mv_poly_zero_coeff _ hnb) hb (by rw [b_prime_decomposition, h0, zero_mul])
  have hW : R.W ≠ 0 := fun h0 => mul_ne_zero (mv_poly_zero_coeff _ hnc) hc0 (by rw [aeval_tower_composition_algebra_tower_analytic_eval, h0, zero_mul])
  have h_extended_model : log_house R.U ≤ H + 7 * T := by
    have : log_house R.U ≤ log_house R.a + (r : ℝ) ^ 4 * L := h_idempotent_prop (fun j => ex r j) (fun j => le_rfl)
    linarith
  have pairwise_condition_2 : log_house R.V ≤ H + 7 * T := by
    have : log_house R.V ≤ log_house (R.c - R.a) + (r : ℝ) ^ 4 * L := h_quadratic_bound_2 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have lift_p_exists : log_house R.W ≤ H + 7 * T := by
    have : log_house R.W ≤ log_house R.c + (r : ℝ) ^ 4 * L := nonvanishing_or_specialization_dichotomy_result (fun j => ex r j) (fun j => le_rfl)
    linarith
  have h_forall_u_y : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → log_house (∏ j, u j ^ k j) ≤ log_house y + (r : ℝ) ^ 4 * L) →
      log_house y ≤ H + 6 * T → log_house (∏ j, u j ^ (ex r j - 1)) ≤ H + 7 * T := fun u y hs hy => by
    have := hs (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have lie_subalgebra_from_embedding : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → log_house (∏ j, u j ^ k j) ≤ log_house y + (r : ℝ) ^ 4 * L) →
      log_house y ≤ H + 6 * T → ∀ j, log_house (u j) ≤ H + 7 * T := fun u y hs hy j => by
    have h1 := hs (fun i => if i = j then 1 else 0) (fun i => by
      split_ifs with hij
      · subst hij; exact ex_lower_bound_algebraic_height_and_house_bound r hr i
      · exact Nat.zero_le _)
    have h2 : (∏ i, u i ^ (if i = j then 1 else 0)) = u j := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [h2] at h1
    linarith
  have h_log_bound_26 : log_house (R.a * R.ζ ^ r) ≤ H + 7 * T := by
    have h1 : mean_log_abs_norm R.a / (finrank ℚ F : ℝ) ≤ log_house R.a := by
      rw [div_le_iff₀ (by linarith)]; have := h_log_bound_39 R.a ha; linarith
    linarith
  have h_log_house_bound_19 : log_house ((R.c - R.a) * R.ξ ^ r) ≤ H + 7 * T := by
    have h1 : mean_log_abs_norm (R.c - R.a) / (finrank ℚ F : ℝ) ≤ log_house (R.c - R.a) := by
      rw [div_le_iff₀ (by linarith)]; have := h_log_bound_39 _ hb; linarith
    linarith
  have mem_integral_closure_subring_div : ∀ s : ℝ, 0 ≤ s → (H + s) / r ≤ H / r + s / 2 := fun s hs => by
    rw [add_div]
    have : s / r ≤ s / 2 := div_le_div_of_nonneg_left hs (by norm_num) norm_inv_two_real_le_one
    linarith
  have h_log_house_bound_17 : log_house (solution_vector R finite_index_full_lattice.forall_from_sigma_predicate) ≤ H / r + 4 * T := by
    show log_house R.α ≤ _
    have h1 : log_house R.a / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hla hr0
    have := mem_integral_closure_subring_div (6 * T) (by linarith)
    linarith
  have log_house_bound_9 : log_house (solution_vector R finite_index_full_lattice.weight_of_pair) ≤ H / r + 4 * T := by
    show log_house R.β ≤ _
    have h1 : log_house (R.c - R.a) / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hlb hr0
    have := mem_integral_closure_subring_div (6 * T) (by linarith)
    linarith
  have all_scalars_in_lattice_implies_zero : log_house (solution_vector R finite_index_full_lattice.coefficient_zero_on_inr) ≤ H + 18 * T := by
    have e : solution_vector R finite_index_full_lattice.coefficient_zero_on_inr = ((R.μ * (R.pointwise_subset_of_family_eq ^ r * R.nb * R.primrec_composition_preserves_relation * R.nonarchimedean_valuation_sum_bound) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      show (R.μ : 𝓞 F) * R.U * R.a₁ = _
      unfold solution_constraints_structure.a₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.pointwise_subset_of_family_eq : 𝓞 F) ^ r * R.nb * R.primrec_composition_preserves_relation)) * a_prime_decomposition
    rw [e]
    have h1 := lmul ((R.μ * (R.pointwise_subset_of_family_eq ^ r * R.nb * R.primrec_composition_preserves_relation * R.nonarchimedean_valuation_sum_bound) : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.pointwise_subset_of_family_eq ^ r * R.nb * R.primrec_composition_preserves_relation * R.nonarchimedean_valuation_sum_bound)
    have := pm (R.pointwise_subset_of_family_eq ^ r * R.nb * R.primrec_composition_preserves_relation) R.nonarchimedean_valuation_sum_bound
    have := pm (R.pointwise_subset_of_family_eq ^ r * R.nb) R.primrec_composition_preserves_relation
    have := pm (R.pointwise_subset_of_family_eq ^ r) R.nb
    linarith
  have conjugation_preserves_graded_membership : log_house (solution_vector R finite_index_full_lattice.index_three) ≤ H + 18 * T := by
    have e : solution_vector R finite_index_full_lattice.index_three = ((R.μ * (R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.primrec_composition_preserves_relation * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      show (R.μ : 𝓞 F) * R.V * R.b₁ = _
      unfold solution_constraints_structure.b₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.multi_index_sub_add_single : 𝓞 F) ^ r * R.nonarchimedean_valuation_sum_bound * R.primrec_composition_preserves_relation)) * b_prime_decomposition
    rw [e]
    have h1 := lmul ((R.μ * (R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.primrec_composition_preserves_relation * R.nb) : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.primrec_composition_preserves_relation * R.nb)
    have := pm (R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.primrec_composition_preserves_relation) R.nb
    have := pm (R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound) R.primrec_composition_preserves_relation
    have := pm (R.multi_index_sub_add_single ^ r) R.nonarchimedean_valuation_sum_bound
    linarith
  have log_house_bound_14 : ∀ y : 𝓞 F, log_house y ≤ H + 6 * T → log_house ((R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y) ≤ H + 18 * T := fun y hy => by
    have e : (R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y = ((R.μ * R.M₁ : ℤ) : 𝓞 F) * y := by push_cast; ring
    rw [e]
    have h1 := lmul ((R.μ * R.M₁ : ℤ) : 𝓞 F) y
    rw [lint] at h1
    have := pm R.μ R.M₁
    linarith
  have lambda_slope : log_house (solution_vector R finite_index_full_lattice.a) ≤ H + 18 * T := log_house_bound_14 _ hla
  have h_lin_indep_11 : log_house (solution_vector R finite_index_full_lattice.b) ≤ H + 18 * T := log_house_bound_14 _ hlb
  have h_c_bound : log_house (solution_vector R finite_index_full_lattice.c) ≤ H + 18 * T := log_house_bound_14 _ hlc
  have lm : log_house (solution_vector R finite_index_full_lattice.m) ≤ 14 * T := by
    show log_house ((R.μ : 𝓞 F) ^ 2) ≤ _
    rw [pow_two]
    have := lmul (R.μ : 𝓞 F) (R.μ : 𝓞 F)
    rw [lint] at this
    linarith
  have ext_lie_algebra_height_and_submodule : log_house (R.ζ ^ r * R.a₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ζ ^ r * R.a₂ * R.U = (R.nonarchimedean_valuation_sum_bound : 𝓞 F) * (R.a * R.ζ ^ r) := by
      linear_combination (-(R.ζ ^ r)) * a_prime_decomposition
    have h1 := prime_divides_exponent (R.ζ ^ r * R.a₂) R.U hU
    rw [e] at h1
    have h2 := lmul (R.nonarchimedean_valuation_sum_bound : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left h_extended_model moller_column_decomposition
    linarith
  have extract_binary_predicate : log_house (R.ξ ^ r * R.b₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ξ ^ r * R.b₂ * R.V = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      linear_combination (-(R.ξ ^ r)) * b_prime_decomposition
    have h1 := prime_divides_exponent (R.ξ ^ r * R.b₂) R.V hV
    rw [e] at h1
    have h2 := lmul (R.nb : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left pairwise_condition_2 moller_column_decomposition
    linarith
  have log_house_bound_4 : log_house R.c₂ ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₂ * R.W = (R.primrec_composition_preserves_relation : 𝓞 F) * R.c := by linear_combination (-1 : 𝓞 F) * aeval_tower_composition_algebra_tower_analytic_eval
    have h1 := prime_divides_exponent R.c₂ R.W hW
    rw [e] at h1
    have h2 := lmul (R.primrec_composition_preserves_relation : 𝓞 F) R.c
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left lift_p_exists moller_column_decomposition
    linarith
  have good_covering_symplectic : log_house R.a₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.a₁ = ((R.pointwise_subset_of_family_eq ^ r * R.nb * R.primrec_composition_preserves_relation : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) := by
      unfold solution_constraints_structure.a₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.pointwise_subset_of_family_eq ^ r * R.nb * R.primrec_composition_preserves_relation : ℤ) : 𝓞 F) (R.ζ ^ r * R.a₂)
    rw [lint] at h1
    have := pm (R.pointwise_subset_of_family_eq ^ r * R.nb) R.primrec_composition_preserves_relation
    have := pm (R.pointwise_subset_of_family_eq ^ r) R.nb
    linarith
  have lb1 : log_house R.b₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.b₁ = ((R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.primrec_composition_preserves_relation : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) := by
      unfold solution_constraints_structure.b₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.primrec_composition_preserves_relation : ℤ) : 𝓞 F) (R.ξ ^ r * R.b₂)
    rw [lint] at h1
    have := pm (R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound) R.primrec_composition_preserves_relation
    have := pm (R.multi_index_sub_add_single ^ r) R.nonarchimedean_valuation_sum_bound
    linarith
  have map_sum_linear : log_house R.c₁ ≤ (finrank ℚ F : ℝ) * H + 12 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₁ = ((R.multi_index_sub_add_single ^ r * R.pointwise_subset_of_family_eq ^ r * R.nonarchimedean_valuation_sum_bound * R.nb : ℤ) : 𝓞 F) * R.c₂ := by
      unfold solution_constraints_structure.c₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.multi_index_sub_add_single ^ r * R.pointwise_subset_of_family_eq ^ r * R.nonarchimedean_valuation_sum_bound * R.nb : ℤ) : 𝓞 F) R.c₂
    rw [lint] at h1
    have := pm (R.multi_index_sub_add_single ^ r * R.pointwise_subset_of_family_eq ^ r * R.nonarchimedean_valuation_sum_bound) R.nb
    have := pm (R.multi_index_sub_add_single ^ r * R.pointwise_subset_of_family_eq ^ r) R.nonarchimedean_valuation_sum_bound
    have := pm (R.multi_index_sub_add_single ^ r) (R.pointwise_subset_of_family_eq ^ r)
    linarith
  have log_house_bound_7 : log_house R.s₀ ≤ (finrank ℚ F : ℝ) * H + 7 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hlc moller_character_formula
    linarith only [house_bound_2, h1, h_degree_bound_57, h_rank_bound_3]
  have l_pow_tendsto_zero : log_house R.t₀ ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) := by linear_combination derivation_mul_valuation_bound_valuation_quadratic_form_bounds
    have h1 := prime_divides_exponent R.t₀ R.c hc0
    rw [e] at h1
    have h2 := additive_rank_one_proportionality_and_smooth_section_extension (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [lint, neg_preserves_membership] at h2
    have h3 := lmul R.s₀ R.a
    have h4 : max (iterate_F_R R.M₀) (log_house (R.s₀ * R.a)) ≤ iterate_F_R R.M₀ + log_house (R.s₀ * R.a) :=
      max_le (by linarith [log_house_nonneg (R.s₀ * R.a)]) (by linarith [valuation_nonneg_witt_vector_weight_filtration R.M₀])
    have h5 := mul_le_mul_of_nonneg_left hlc moller_column_decomposition
    linarith
  have finite_set_enumerable : log_house (R.s₀ + R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 17 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := additive_rank_one_proportionality_and_smooth_section_extension R.s₀ R.t₀
    have h2 : max (log_house R.s₀) (log_house R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) l_pow_tendsto_zero
    linarith
  have h_log_house_bound_15 : log_house (solution_vector R finite_index_full_lattice.teichmuller_product) ≤ 3 * H + 21 * T := by
    show log_house R.φ ≤ _
    unfold solution_constraints_structure.φ
    have h1 := h_forall_u_y R.twisted_action_on_triple R.a h_idempotent_prop hla
    have h2 := h_forall_u_y R.ub (R.c - R.a) h_quadratic_bound_2 hlb
    have h3 := h_forall_u_y R.nonunit_shift_preserves_nonunit R.c nonvanishing_or_specialization_dichotomy_result hlc
    have := lmul ((∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1))) (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1))
    have := lmul (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
    linarith
  have log_house_bound_2 : log_house (solution_vector R (finite_index_full_lattice.q 0)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := by
    show log_house (R.t₀ * R.b₁ * R.c₁) ≤ _
    have := lmul (R.t₀ * R.b₁) R.c₁
    have := lmul R.t₀ R.b₁
    linarith
  have h_log_bound_42 : log_house (solution_vector R (finite_index_full_lattice.q 1)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show log_house ((R.s₀ + R.t₀) * R.a₁ * R.c₁) ≤ _
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.c₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    linarith
  have h_log_house_3 : log_house (solution_vector R (finite_index_full_lattice.q 2)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show log_house (R.t₀ * R.b₁ * R.a₁ - (R.s₀ + R.t₀) * R.a₁ * R.b₁) ≤ _
    have h1 := lsub (R.t₀ * R.b₁ * R.a₁) ((R.s₀ + R.t₀) * R.a₁ * R.b₁)
    have := lmul (R.t₀ * R.b₁) R.a₁
    have := lmul R.t₀ R.b₁
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.b₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    have h2 : max (log_house (R.t₀ * R.b₁ * R.a₁)) (log_house ((R.s₀ + R.t₀) * R.a₁ * R.b₁)) ≤
        4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) (by linarith)
    linarith
  have h_lie_action := lie_subalgebra_from_embedding R.twisted_action_on_triple R.a h_idempotent_prop hla
  have lub := lie_subalgebra_from_embedding R.ub (R.c - R.a) h_quadratic_bound_2 hlb
  have lie_subalgebra_result := lie_subalgebra_from_embedding R.nonunit_shift_preserves_nonunit R.c nonvanishing_or_specialization_dichotomy_result hlc
  have h_h_bound : H / r ≤ H := div_le_self H0 (by linarith)
  have h_degree_eq_3 : ((extended_degree_bound (finrank ℚ F) r : ℕ) : ℝ) * L = 100 * T := by rw [hcF, hT]; ring
  refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases x with i | i | ⟨v, j⟩
    · fin_cases i
      · exact le_trans h_log_house_bound_17 (by linarith)
      · exact le_trans log_house_bound_9 (by linarith)
      · exact le_trans all_scalars_in_lattice_implies_zero (by linarith)
      · exact le_trans conjugation_preserves_graded_membership (by linarith)
      · exact le_trans lambda_slope (by linarith)
      · exact le_trans h_lin_indep_11 (by linarith)
      · exact le_trans h_c_bound (by linarith)
      · exact le_trans lm (by linarith)
      · exact le_trans (l_pow_tendsto_zero : log_house (solution_vector R finite_index_full_lattice.s) ≤ _) (by linarith)
      · exact le_trans (finite_set_enumerable : log_house (solution_vector R finite_index_full_lattice.t) ≤ _) (by linarith)
      · exact le_trans h_log_house_bound_15 (by linarith)
    · fin_cases i
      · exact le_trans log_house_bound_2 (by linarith)
      · exact le_trans h_log_bound_42 (by linarith)
      · exact le_trans h_log_house_3 (by linarith)
    · fin_cases v
      · exact le_trans (h_lie_action j : log_house (solution_vector R (finite_index_full_lattice.u 0 j)) ≤ _) (by linarith)
      · exact le_trans (lub j : log_house (solution_vector R (finite_index_full_lattice.u 1 j)) ≤ _) (by linarith)
      · exact le_trans (lie_subalgebra_result j : log_house (solution_vector R (finite_index_full_lattice.u 2 j)) ≤ _) (by linarith)
  · rw [h_degree_eq_3]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [h_degree_eq_3]; linarith
  · rw [h_degree_eq_3]; linarith
  · rw [h_degree_eq_3]; linarith

end bounded_height_framework_2.F
