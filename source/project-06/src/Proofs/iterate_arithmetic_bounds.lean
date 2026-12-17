import Proofs.pigeonhole_degree_height
import Proofs.fast_growing_iterate_bounds
import Proofs.canonical_height_bounds

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

namespace iterate_arithmetic_bounds

variable {G : ℕ → ℕ} {b : ℕ}

theorem iterate_sum_bound_iterate_arithmetic_bounds (h : good_function_structure_probabilistic_independence_bounds G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x + y ≤ G^[l] b :=
  h.up (h.c_plus_8_le_C (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem iterate_product_bound_iterate_arithmetic_bounds (h : good_function_structure_probabilistic_independence_bounds G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x * y ≤ G^[l] b :=
  h.up (h.entropy_subadditive (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem iterate_power_bound_iterate_arithmetic_bounds (h : good_function_structure_probabilistic_independence_bounds G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x ^ y ≤ G^[l] b :=
  h.up (h.two_pow_q_le_C (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem iterate_apply_bound (h : good_function_structure_probabilistic_independence_bounds G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) : G x ≤ G^[l] b :=
  h.up (h.iterate_bound_apply_g hx) hl

theorem iterate_factorial_bound (h : good_function_structure_probabilistic_independence_bounds G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) :
    x.factorial ≤ G^[l] b :=
  h.up (h.factorial_le_iterate_succ_iterate_growth_coefficient hx) hl

theorem iterate_self_bound (h : good_function_structure_probabilistic_independence_bounds G) (c : ℕ) : c ≤ G^[c] b := (Nat.le_add_left c b).trans (h.iterate_g_sum_bound c b)

theorem bounded_iterate_to_single_bound {G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {i x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99 := by omega) :
    x ≤ G' b :=
  (level_relation.lift (i := 0) left_kernel_of_one_minus_eps).le hx hi

theorem monotone_in_constant {d : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] {C C' : ℝ} (hC : C ≤ C')
    (h : matrix_construction_from_independent_vectors d μ C) : matrix_construction_from_independent_vectors d μ C' := by
  intro F _ _ hd y w L Y hL hy nonvanishing_log_representation hind
  have h_log_d_le_e : 1 ≤ discr_log_bound_height_bound_monomial_system F := (height_function_axioms_number_field_p_adic_transfer_3 F).1
  have h_span_ideal : C * discr_log_bound_height_bound_monomial_system F ≤ C' * discr_log_bound_height_bound_monomial_system F := mul_le_mul_of_nonneg_right hC (by linarith)
  obtain ⟨t, v, det_bound_divisibility, hb⟩ := h F hd y w L Y hL hy (by linarith) hind
  exact ⟨t, v, det_bound_divisibility, fun b i => ⟨(hb b i).1.trans (by linarith), (hb b i).2⟩⟩

theorem min_product_inequality {x y z : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ x * y) (hz : 1 ≤ x * z) : 1 ≤ x * min y z := by
  rw [mul_min_of_nonneg _ _ hx]; exact le_min hy hz

end iterate_arithmetic_bounds


set_option maxHeartbeats 800000 in
open iterate_arithmetic_bounds in
theorem holds_pigeonhole_degree_height_bounds : iterate_arithmetic_bounds := by
  intro h_main_hypothesis_8 h_inj_result h_intro_71 computable_expression hP G G' left_kernel_of_one_minus_eps wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g r
    hn hsize hden hnum hgr
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.2 (by rintro rfl; norm_num at hgr)
  have h_g_le_n_2 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨r₀, hr₀⟩ : ∃ x : ℝ, x = 1 / g := ⟨_, rfl⟩
  have hr_zero : 0 < r₀ := by rw [hr₀]; positivity
  have g_r0_product : (g : ℝ) * r₀ = 1 := by rw [hr₀]; field_simp
  have h_r0_le_one : r₀ ≤ 1 := by nlinarith
  have hr₀r : r₀ ≤ r := by nlinarith
  have hN₀ : bounded_specialization_degree_and_height γ α den (G g) := by
    obtain ⟨h1, h2⟩ := bound γ α den g hden
    exact ⟨fun R _ c => (h1 R c).trans (hG.lower_tail_sup g).le, h2⟩
  have h_log_le_transfer : ∀ q, bounded_specialization_degree_and_height γ (variable_index_type_number_field_p_adic_transfer α β (finsupp_degree_eq σ κ))
      (generator_system den num e u a E (Subtype.val : finsupp_degree_eq σ κ → σ →₀ ℕ) q) (G (g + 2)) := by
    intro q
    obtain ⟨h1, h2⟩ := bound _ _ _ (g + 2) (h_inj_result γ α β σ den num e u a E κ g hden hnum (by omega) q)
    exact ⟨fun R _ c => (h1 R c).trans (hG.lower_tail_sup _).le, h2⟩
  obtain ⟨C, h_extend_scalars, hC⟩ := short d (finsupp_degree_eq σ κ)
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  have h_c0_nonneg : 0 ≤ C₀ := hC₀ ▸ le_max_right C 0
  have h_abs_eq : |C₀| = C₀ := abs_of_nonneg h_c0_nonneg
  have matrix_construction : matrix_construction_from_independent_vectors d (finsupp_degree_eq σ κ) C₀ := monotone_in_constant (hC₀ ▸ le_max_left C 0) hC
  have h_c0_le_g : C₀ ≤ (G (d + card (finsupp_degree_eq σ κ)) : ℝ) := hC₀ ▸ max_le h_extend_scalars (Nat.cast_nonneg _)
  obtain ⟨c₀, c0_le_t1, hc₀⟩ := algebra d (G g) n k a a' κ E hn
  obtain ⟨W₀, h_min_model⟩ : ∃ x : ℝ, x = r₀ + κ * k + |C₀| + 1 := ⟨_, rfl⟩
  obtain ⟨fixed_point_automorphism, h_find_spec⟩ : ∃ x : ℝ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = k + a * k + (d + 1 + E) * fixed_point_automorphism + 2 * W₀ := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ x : ℝ, x = k + d * (2 * fixed_point_automorphism + W₀ + card (finsupp_degree_eq σ κ) * W₀ +
      (card (finsupp_degree_eq σ κ)).factorial) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x : ℕ, x = 2 + κ * k + G (d + card (finsupp_degree_eq σ κ)) := ⟨_, rfl⟩
  obtain ⟨sum_of_coefficients, hpn⟩ : ∃ x : ℕ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : ℕ, x = k + a * k + (d + 1 + E) * sum_of_coefficients + 2 * w := ⟨_, rfl⟩
  obtain ⟨n_nonzero, haN⟩ : ∃ x : ℕ, x = c₀ * t + 1 + a' * w + d * a' * w := ⟨_, rfl⟩
  obtain ⟨tower_function_growth_tower_construction, h_place_height⟩ : ∃ x : ℕ, x = n_nonzero + w + g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℕ, x = k + d * (2 * sum_of_coefficients + w + card (finsupp_degree_eq σ κ) * w +
      (card (finsupp_degree_eq σ κ)).factorial) := ⟨_, rfl⟩
  have h_kappa_trans : (0 : ℝ) ≤ κ * k := by positivity
  have w_zero_nonneg : 0 ≤ W₀ := by rw [h_min_model]; linarith [abs_nonneg C₀]
  have w_zero_le_w : W₀ ≤ w := by rw [h_min_model, h_abs_eq, hw]; push_cast; linarith
  have h_bounded_eq_sum : fixed_point_automorphism = sum_of_coefficients := by rw [h_find_spec, hpn]; push_cast; ring
  have h_tendsto_2 : T ≤ t := by rw [hT, ht, h_bounded_eq_sum]; push_cast; linarith
  have valuation_subring_integral_2 : 0 ≤ T := by
    rw [hT, h_bounded_eq_sum]
    have : (0 : ℝ) ≤ (d + 1 + E) * sum_of_coefficients := by positivity
    have : (0 : ℝ) ≤ a * k := by positivity
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h_k1_le_k : K₁ ≤ K := by
    rw [hK₁, hK, h_bounded_eq_sum]
    have := mul_le_mul_of_nonneg_left w_zero_le_w (by positivity : (0 : ℝ) ≤ d * (1 + card (finsupp_degree_eq σ κ)))
    push_cast; linarith
  have hAa : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ n_nonzero := by
    have := mul_le_mul_of_nonneg_left h_tendsto_2 (by positivity : (0 : ℝ) ≤ c₀)
    have := mul_le_mul_of_nonneg_left w_zero_le_w (by positivity : (0 : ℝ) ≤ a' + d * a')
    rw [haN]; push_cast; linarith
  have h_poly_coeff_nonneg : 0 ≤ c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c₀) valuation_subring_integral_2
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ a' + d * a') w_zero_nonneg
    linarith
  have g_le_tower : g ≤ tower_function_growth_tower_construction := by rw [h_place_height]; omega
  have h_second_component_4 : w ≤ tower_function_growth_tower_construction := by rw [h_place_height]; omega
  have degree_le_growth : n_nonzero ≤ tower_function_growth_tower_construction := by rw [h_place_height]; omega
  have prod_in_weight_submodule : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ tower_function_growth_tower_construction := hAa.trans (by exact_mod_cast degree_le_growth)
  have h_bound_58 : W₀ ≤ tower_function_growth_tower_construction := w_zero_le_w.trans (by exact_mod_cast h_second_component_4)
  have hdb : d ≤ tower_function_growth_tower_construction := by omega
  have commutator_in_r : 1 ≤ (tower_function_growth_tower_construction : ℝ) * r₀ := by
    have := mul_le_mul_of_nonneg_right (show (g : ℝ) ≤ tower_function_growth_tower_construction by exact_mod_cast g_le_tower) hr_zero.le
    linarith
  obtain ⟨Γ, hΓ, partial_sum_bound⟩ := computable_expression _ W₀ r₀ d tower_function_growth_tower_construction h_poly_coeff_nonneg w_zero_nonneg hr_zero prod_in_weight_submodule h_bound_58 hdb commutator_in_r
  have eq_sum_gamma : ∑ j ∈ Finset.range d, Γ j ≤ d * (6 * tower_function_growth_tower_construction ^ 3 + 2) ^ (d + 1) := by
    calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ _j ∈ Finset.range d, (6 * tower_function_growth_tower_construction ^ 3 + 2) ^ (d + 1) :=
          Finset.sum_le_sum fun j hj => (partial_sum_bound j).trans
            (Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hj; omega))
      _ = d * (6 * tower_function_growth_tower_construction ^ 3 + 2) ^ (d + 1) := by simp
  obtain ⟨k₀, hk₀⟩ : ∃ x : ℕ, x = G (d + G g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) := ⟨_, rfl⟩
  have h_schmidt_pigeonhole : axiom_of_schmidt_pigeonhole_witt_vectors d (G g) n k a a' κ E c₀ Γ k₀ := by rw [hk₀]; exact hc₀ Γ
  obtain ⟨k', hk'⟩ : ∃ x : ℕ, x = k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j +
      ∑ _q : β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ, G (g + 2) + ⌈K₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρ', h_wide_result, h_one_le_rho⟩ := wide d (variable_index_type_number_field_p_adic_transfer α β (finsupp_degree_eq σ κ))
    (β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ) n (d + 1) k' hn (by omega)
  have h_pos_5 : 0 < ρ' := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg _)
  have log_cubed_bound : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have valuation_extension_property_via_adjoin : k ≤ G^[0] g := by show k ≤ g; omega
  have ld : d ≤ G^[0] g := by show d ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have h_kappa_le_g : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have h_left_inverse : card β ≤ G^[0] g := by show card β ≤ g; omega
  have card_le_g : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have q_times_H1_times_exp_le_H1_pi : 2 ≤ G^[2] g := iterate_self_bound hG 2
  have H1_pi_plus_terms_le_exp_T : 3 ≤ G^[3] g := iterate_self_bound hG 3
  have cp_log_q_times_H1_pi_le_q_times : 4 ≤ G^[4] g := iterate_self_bound hG 4
  have height_plus_one_le_two_pow_bit : 6 ≤ G^[6] g := iterate_self_bound hG 6
  have not_dvd_eight : 8 ≤ G^[8] g := iterate_self_bound hG 8
  have h_iterate_sum_lower_bound : κ + 1 ≤ G^[1] g := iterate_sum_bound_iterate_arithmetic_bounds hG h_kappa_le_g l1
  have lm : card (finsupp_degree_eq σ κ) ≤ G^[2] g := (h_intro_71 σ κ).trans (iterate_power_bound_iterate_arithmetic_bounds hG h_iterate_sum_lower_bound card_le_g)
  have h_iterate_bound_2 : G g ≤ G^[1] g := iterate_apply_bound hG log_cubed_bound
  have h_lin_indep_9 : G (d + card (finsupp_degree_eq σ κ)) ≤ G^[4] g := iterate_apply_bound hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 3) hG ld lm)
  have lw : w ≤ G^[5] g := by
    rw [hw]; exact iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 3) hG q_times_H1_times_exp_le_H1_pi (iterate_product_bound_iterate_arithmetic_bounds (l := 1) hG h_kappa_le_g valuation_extension_property_via_adjoin)) h_lin_indep_9
  have coeff_sum_le_iter : sum_of_coefficients ≤ G^[4] g := by
    rw [hpn]; exact iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_product_bound_iterate_arithmetic_bounds (l := 2) hG h_iterate_bound_2 (iterate_sum_bound_iterate_arithmetic_bounds (l := 1) hG valuation_extension_property_via_adjoin l1)) (iterate_product_bound_iterate_arithmetic_bounds (l := 3) hG q_times_H1_times_exp_le_H1_pi ld)
  have main_result_88 : d + 1 ≤ G^[1] g := iterate_sum_bound_iterate_arithmetic_bounds hG ld l1
  have lt : t ≤ G^[7] g := by
    rw [ht]
    exact iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 6) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 2) hG valuation_extension_property_via_adjoin (iterate_product_bound_iterate_arithmetic_bounds (l := 1) hG la valuation_extension_property_via_adjoin))
      (iterate_product_bound_iterate_arithmetic_bounds (l := 5) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 2) hG main_result_88 lE) coeff_sum_le_iter)) (iterate_product_bound_iterate_arithmetic_bounds (l := 6) hG q_times_H1_times_exp_le_H1_pi lw)
  have sum_iterate_bound : d + G g + n + k + a + a' + κ + E ≤ G^[8] g :=
    iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 7) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 6) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 5) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 4) hG
      (iterate_sum_bound_iterate_arithmetic_bounds (l := 3) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 2) hG ld h_iterate_bound_2) ln) valuation_extension_property_via_adjoin) la) la') h_kappa_le_g) lE
  have h_lower_bound_5 : c₀ ≤ G^[9] g := c0_le_t1.trans (iterate_apply_bound hG sum_iterate_bound)
  have degree_bound_le_iterate : n_nonzero ≤ G^[13] g := by
    rw [haN]
    exact iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 12) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 11) hG (iterate_product_bound_iterate_arithmetic_bounds (l := 10) hG h_lower_bound_5 lt) l1)
      (iterate_product_bound_iterate_arithmetic_bounds (l := 6) hG la' lw)) (iterate_product_bound_iterate_arithmetic_bounds (l := 6) hG (iterate_product_bound_iterate_arithmetic_bounds (l := 1) hG ld la') lw)
  have h_applied_6 : tower_function_growth_tower_construction ≤ G^[15] g := by rw [h_place_height]; exact iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 14) hG degree_bound_le_iterate lw) log_cubed_bound
  have h_sum_bound_6 : ∑ j ∈ Finset.range d, Γ j ≤ G^[20] g := eq_sum_gamma.trans (iterate_product_bound_iterate_arithmetic_bounds hG ld (iterate_power_bound_iterate_arithmetic_bounds (l := 19) hG
    (iterate_sum_bound_iterate_arithmetic_bounds (l := 18) hG (iterate_product_bound_iterate_arithmetic_bounds (l := 17) hG height_plus_one_le_two_pow_bit (iterate_power_bound_iterate_arithmetic_bounds (l := 16) hG h_applied_6 H1_pi_plus_terms_le_exp_T)) q_times_H1_times_exp_le_H1_pi) main_result_88))
  have k0_le_iterate : k₀ ≤ G^[22] g := by rw [hk₀]; exact iterate_apply_bound hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 21) hG sum_iterate_bound h_sum_bound_6)
  have h_lattice_le_t : ⌈T⌉₊ ≤ G^[7] g := (Nat.ceil_le.2 h_tendsto_2).trans lt
  have h_card_degree_bound : card (finsupp_degree_eq σ κ) * card (finsupp_degree_eq σ κ) ≤ G^[3] g := iterate_product_bound_iterate_arithmetic_bounds hG lm lm
  have h_card_bound_13 : card (β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ) =
      card β + (2 + card (finsupp_degree_eq σ κ) * card (finsupp_degree_eq σ κ)) := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod]
  have card_sum_bound_3 : card (β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ) ≤ G^[5] g := by
    rw [h_card_bound_13]; exact iterate_sum_bound_iterate_arithmetic_bounds hG h_left_inverse (iterate_sum_bound_iterate_arithmetic_bounds (l := 4) hG q_times_H1_times_exp_le_H1_pi h_card_degree_bound)
  have h_norm_sq_sum : ∑ _q : β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ, G (g + 2) =
      card (β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ) * G (g + 2) := by
    simp [Finset.sum_const, Finset.card_univ]
  have h_sum_bound_12 : ∑ _q : β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ, G (g + 2) ≤ G^[6] g := by
    rw [h_norm_sq_sum]; exact iterate_product_bound_iterate_arithmetic_bounds hG card_sum_bound_3 (iterate_apply_bound (l := 4) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 3) hG log_cubed_bound q_times_H1_times_exp_le_H1_pi))
  have def_index_map : ⌈K₁⌉₊ ≤ G^[10] g := by
    refine (Nat.ceil_le.2 h_k1_le_k).trans ?_
    rw [hK]
    exact iterate_sum_bound_iterate_arithmetic_bounds hG valuation_extension_property_via_adjoin (iterate_product_bound_iterate_arithmetic_bounds (l := 9) hG ld (iterate_sum_bound_iterate_arithmetic_bounds (l := 8) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 7) hG
      (iterate_sum_bound_iterate_arithmetic_bounds (l := 6) hG (iterate_product_bound_iterate_arithmetic_bounds (l := 5) hG q_times_H1_times_exp_le_H1_pi coeff_sum_le_iter) lw) (iterate_product_bound_iterate_arithmetic_bounds (l := 6) hG lm lw)) (iterate_factorial_bound (l := 3) hG lm)))
  have is_upper_bound : k' ≤ G^[28] g := by
    rw [hk']
    exact iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 27) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 26) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 25) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 24) hG
      (iterate_sum_bound_iterate_arithmetic_bounds (l := 23) hG k0_le_iterate valuation_extension_property_via_adjoin) q_times_H1_times_exp_le_H1_pi) h_lattice_le_t) h_sum_bound_6) h_sum_bound_12) def_index_map
  have h_bound_65 : card (variable_index_type_number_field_p_adic_transfer α β (finsupp_degree_eq σ κ)) = card α + card β +
      (4 + (card (finsupp_degree_eq σ κ) + card (finsupp_degree_eq σ κ) * (card (finsupp_degree_eq σ κ) * 2))) := by
    simp only [variable_index_type_number_field_p_adic_transfer, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have card_bound_10 : card (variable_index_type_number_field_p_adic_transfer α β (finsupp_degree_eq σ κ)) ≤ G^[7] g := by
    rw [h_bound_65]
    exact iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 1) hG lα h_left_inverse) (iterate_sum_bound_iterate_arithmetic_bounds (l := 6) hG cp_log_q_times_H1_pi_le_q_times (iterate_sum_bound_iterate_arithmetic_bounds (l := 5) hG lm
      (iterate_product_bound_iterate_arithmetic_bounds (l := 4) hG lm (iterate_product_bound_iterate_arithmetic_bounds (l := 3) hG lm q_times_H1_times_exp_le_H1_pi))))
  have h_g_bound : G (d + card (variable_index_type_number_field_p_adic_transfer α β (finsupp_degree_eq σ κ)) +
      card (β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ) + n + (d + 1) + k') ≤ G^[30] g :=
    iterate_apply_bound hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 29) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 11) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 10) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 9) hG
      (iterate_sum_bound_iterate_arithmetic_bounds (l := 8) hG ld card_bound_10) card_sum_bound_3) ln) main_result_88) is_upper_bound)
  have one_le_pow_bound : (1 : ℝ) ≤ G' g := by exact_mod_cast hg.trans (bounded_iterate_to_single_bound left_kernel_of_one_minus_eps log_cubed_bound)
  have h_degree_bound_23 : ((4 * g * (G (d + card (finsupp_degree_eq σ κ)) + 1) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast bounded_iterate_to_single_bound left_kernel_of_one_minus_eps (iterate_product_bound_iterate_arithmetic_bounds (l := 6) hG (iterate_product_bound_iterate_arithmetic_bounds (l := 5) hG cp_log_q_times_H1_pi_le_q_times log_cubed_bound) (iterate_sum_bound_iterate_arithmetic_bounds (l := 5) hG h_lin_indep_9 l1))
  have h_bound_67 : ((8 * E * d ^ 2 + 1 : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast bounded_iterate_to_single_bound left_kernel_of_one_minus_eps (iterate_sum_bound_iterate_arithmetic_bounds (l := 11) hG (iterate_product_bound_iterate_arithmetic_bounds (l := 10) hG (iterate_product_bound_iterate_arithmetic_bounds (l := 9) hG not_dvd_eight lE)
      (iterate_power_bound_iterate_arithmetic_bounds (l := 3) hG ld q_times_H1_times_exp_le_H1_pi)) l1)
  have iterate_product_bound := bounded_iterate_to_single_bound left_kernel_of_one_minus_eps (iterate_product_bound_iterate_arithmetic_bounds (l := 31) hG
    (iterate_sum_bound_iterate_arithmetic_bounds (l := 7) hG h_sum_bound_12 l1) h_g_bound)
  have h_g_nonneg : (0 : ℝ) ≤ G' g := by linarith
  have h₁ : (1 : ℝ) ≤ G' g * 1 := by linarith
  have h₂ : (1 : ℝ) ≤ G' g * (r₀ / (4 * (|C₀| + 1))) := by
    rw [h_abs_eq, hr₀, div_div, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    push_cast at h_degree_bound_23
    have := mul_le_mul_of_nonneg_left h_c0_le_g (by positivity : (0 : ℝ) ≤ 4 * g)
    linarith
  have h₃ : (1 : ℝ) ≤ G' g * (1 / (8 * E * d ^ 2 + 1)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast h_bound_67
  have h₄ : (1 : ℝ) ≤ G' g *
      (ρ' / (((∑ _q : β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ, G (g + 2) : ℕ) : ℝ) + 1)) := by
    generalize ∑ _q : β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ, G (g + 2) = S at iterate_product_bound ⊢
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    have h4 : ((S + 1 : ℝ)) * G (d + card (variable_index_type_number_field_p_adic_transfer α β (finsupp_degree_eq σ κ)) +
        card (β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ) + n + (d + 1) + k') ≤ G' g := by
      exact_mod_cast iterate_product_bound
    have := mul_le_mul_of_nonneg_right h4 h_pos_5.le
    have := mul_le_mul_of_nonneg_left h_wide_result (by positivity : (0 : ℝ) ≤ S + 1)
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = min (min 1 (r₀ / (4 * (|C₀| + 1))))
      (min (1 / (8 * E * d ^ 2 + 1))
        (ρ' / (((∑ _q : β ⊕ Bool ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ, G (g + 2) : ℕ) : ℝ) + 1))) := ⟨_, rfl⟩
  have rho_pos : 0 < ρ := by
    rw [hρ]
    refine lt_min (lt_min one_pos (div_pos hr_zero (by positivity))) (lt_min (by positivity) (div_pos h_pos_5
      (by positivity)))
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ]
    exact min_product_inequality h_g_nonneg (min_product_inequality h_g_nonneg h₁ h₂) (min_product_inequality h_g_nonneg h₃ h₄)
  have h_product_result := h_main_hypothesis_8 height_function_axioms_number_field_p_adic_transfer_3 hP γ α β σ den num e u n k d a a' κ E r₀ hn hr_zero (G g) c₀ k₀ k' C₀ ρ' ρ
    (fun _ => G (g + 2)) Γ hN₀ h_log_le_transfer matrix_construction h_schmidt_pigeonhole (by subst h_min_model h_find_spec hT hK₁; exact ⟨hΓ, hk'.ge⟩) h_pos_5 h_one_le_rho rho_pos
    (hρ ▸ (min_le_left _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_left _ _).trans (min_le_right _ _))
    (hρ ▸ (min_le_right _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_right _ _).trans (min_le_right _ _))
  intro F _ _ hd J γ' c z τ M hIP hγ' h_det_norm_lower_bound h_forall_b_y
  obtain ⟨H, hH, hhom, co_intertwining, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_product_result F hd J γ' c z τ M hIP hγ' h_det_norm_lower_bound h_forall_b_y
  have j_squared_eq_neg_one : 0 ≤ J := by
    have h1 := hIP.discr
    have h2 := (height_function_axioms_number_field_p_adic_transfer_3 F).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h2.trans h1)) rho_pos.le).le
  exact ⟨H, hH, hhom, fun i => (co_intertwining i).trans (mul_le_mul_of_nonneg_right hr₀r j_squared_eq_neg_one), homogeneous_form_eval_diophantine_approximation_main_2⟩

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.matrix_word_data
