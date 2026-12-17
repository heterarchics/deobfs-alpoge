module
public import Proofs.cone_existence_bound
public import Proofs.cone_evaluation_bounds_2
public import Proofs.bilinear_form_variance
public import Proofs.convolution_shift_valuation
public import Proofs.projection_integrability_pairing
public import Proofs.cone_pairing_integrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.global_zeta_properties.height_lower_bounds
open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem local_height_lower_bound_height_lower_bounds (N : Finset (OnePoint (ZMod p))) (z ℓ : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e ∧ z v = ℓ v ⊞₂ e) (η : linear_recurrence_and_polynomial_bounds p W.M) (hfin : η.martingale_integrable)
    (det_function_exists : ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η) (s : OnePoint (ZMod p)) (x : W.M.F) {d : ℝ}
    (hd : dist (η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)) x ≤ d) :
    martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => ℓ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) η -
        norm_from_origin (fibonacci_map_zmod_p p N z s) * d ≤ inner_product_form (fibonacci_map_zmod_p p N z s) x := by
  have h1 : martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => ℓ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) η ≤
      martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) η := by
    unfold martingale_type_via_monotone_linear_growth.divisibility_relation
    rw [Finset.sum_map, Finset.sum_map]
    simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
    refine sub_le_sub_right (Finset.sum_le_sum fun v boolean_component_weight => ?_) _
    obtain ⟨e, he, h_pos_im⟩ := hz v boolean_component_weight
    rw [h_pos_im]
    have hb := martingale_type_via_monotone_linear_growth.height_subadditivity_limit η (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (ℓ v) e
    linarith [det_function_exists e he]
  have h2 := (cone_map_composition_cone_evaluation_decomposition N z).le η hfin
  have h3 := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation η (cone_element_from_finset N z) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)
  rw [cone_max_via_embedding] at h3
  have h4 := (le_abs_self _).trans (entropy_decomposition_determinant.normed_smul_metric_space.cross_inner_product_approx (fibonacci_map_zmod_p p N z s) (η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)) x)
  have h5 := mul_le_mul_of_nonneg_left hd (norm_nonneg_normed_cone_structure_3 (fibonacci_map_zmod_p p N z s))
  have reduction_coordinate_height_dichotomy := inner_symm_normed_cone_structure (η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)) (fibonacci_map_zmod_p p N z s)
  linarith

open spectral_character_approximation.global_zeta_properties.cone_pairing_integrals

variable {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

theorem height_sum_lower_bound (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (hn : 0 < n)
    (N : Finset (OnePoint (ZMod p))) (alg_hom_rename : OnePoint (ZMod p) → Fin 3)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e ∧
      z v = cone_construction_cone_evaluation_decomposition_2 S n (three_cone_family n σ lo hi a (alg_hom_rename v)) (single_cone_family σ c (alg_hom_rename v)) E₁ E₂ v ⊞₂ e)
    (s : OnePoint (ZMod p)) (h_total_degree : 8 * √(n : ℝ) * norm_from_origin (fibonacci_map_zmod_p p N z s) ≤ p) :
    ∑ v ∈ N, three_term_weighted_sum p n σ lo hi a c (alg_hom_rename v) -
        ∑ m ∈ Finset.range n, ∫ μ in open_interval_one_to_p p, ((a m μ : ℝ) - c m μ) * μ ∂inverse_measure_on_Ico p - 2 ≤
      inner_product_form (fibonacci_map_zmod_p p N z s) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have one_le_hi_2 : (1 : ℝ) ≤ hi := by exact_mod_cast hlo.trans hlh
  have transition_matrix_existence : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hP : 16 * ((N.card : ℝ) + 1) ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * ((N.card : ℝ) + 1) ≤ 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi := by
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * hi := by nlinarith
      nlinarith
    linarith
  set N' : Finset (OnePoint (ZMod p)) :=
    (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))) \ N with hN'
  have h_card_bound_34 : (p : ℝ) - N.card ≤ N'.card := by
    have h1 : (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))).card = p := by
      rw [Finset.card_image_of_injective _ OnePoint.coe_injective, Finset.card_univ, ZMod.card]
    have h2 := Finset.le_card_sdiff N (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p)))
    rw [h1] at h2
    have h3 : (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := by
      rcases le_total N.card p with hkp | hkp
      · rw [Nat.cast_sub hkp]
      · have : (p : ℝ) ≤ N.card := by exact_mod_cast hkp
        linarith [Nat.cast_nonneg (α := ℝ) (p - N.card)]
    calc (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := h3
      _ ≤ N'.card := by exact_mod_cast h2
  have third_component_6 : (0 : ℝ) < N'.card := by linarith
  have h_inductive_bound_3 : 3 ≤ N'.card := by
    have : (3 : ℝ) ≤ N'.card := by linarith
    exact_mod_cast this
  set δ : ℝ := 1 / (4 * ((N.card : ℝ) + 1) * (norm_from_origin (fibonacci_map_zmod_p p N z s) + 1)) with h_det_eq_6
  have h_red := norm_nonneg_normed_cone_structure_3 (fibonacci_map_zmod_p p N z s)
  have hδ : 0 < δ := by positivity
  have norm_nonneg_z : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have haJ : ∀ j, decreasing_truncated_sequence_prop n (three_cone_family n σ lo hi a j) := by
    intro j
    fin_cases j
    · exact additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ ha
    · exact cone_partition_and_integral_bounds.cone_constant_subtraction_decomposition.constant_sequence_has_property n lo
    · exact cone_partition_and_integral_bounds.cone_constant_subtraction_decomposition.constant_sequence_has_property n hi
  have h_extra_6 : ∀ j, decreasing_truncated_sequence_prop n (single_cone_family σ c j) := by
    intro j
    fin_cases j
    · exact additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ hc
    · exact norm_nonneg_z
    · exact norm_nonneg_z
  have hρ : ∀ j m, Measurable (difference_cone_family σ lo hi a c j m) ∧
      ∀ μ ∈ open_interval_one_to_p p, (difference_cone_family σ lo hi a c j m μ : ℝ) ≤ μ := by
    intro j m
    refine ⟨interpolation_function_measurable ha hc j m, fun μ hμ => ?_⟩
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
      have h := hμ
      unfold open_interval_one_to_p at h
      exact h
    have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
    fin_cases j
    · show ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ μ
      by_cases h0 : a m μ = 0
      · rw [h0, zero_tsub, mul_zero, NNReal.coe_zero]
        exact hμ0
      · have h1 := (hsupp m μ h0).1
        have h2 : σ * (a m μ - c m μ) ≤ lo :=
          (mul_le_of_le_one_right zero_le (tsub_le_self.trans (imaginary_part_inequality m μ))).trans hσ
        have h3 : ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ lo := by exact_mod_cast h2
        linarith
    · show ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
    · show ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
  have h_teichmuller_mem : ∀ j m, ∀ μ ∈ open_interval_one_to_p p, c m μ < a m μ →
      single_cone_family σ c j m μ + difference_cone_family σ lo hi a c j m μ ≤ three_cone_family n σ lo hi a j m μ := by
    intro j m μ _ hlt
    have hmn : m < n := by
      by_contra hmn
      have h0 : a m μ = 0 := by rw [ha.2.2.2 m (not_lt.1 hmn)]; rfl
      rw [h0] at hlt
      exact (not_lt.2 zero_le) hlt
    fin_cases j
    · show σ * c m μ + σ * (a m μ - c m μ) ≤ σ * a m μ
      rw [← mul_add, add_tsub_cancel_of_le hlt.le]
    · show (0 : ℝ≥0) + min lo μ.toNNReal ≤ truncate_at_j n (fun _ => lo) m μ
      simp [truncate_at_j, hmn]
    · show (0 : ℝ≥0) + min hi μ.toNNReal ≤ truncate_at_j n (fun _ => hi) m μ
      simp [truncate_at_j, hmn]
  have formally_smooth : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ open_interval_one_to_p p, difference_cone_family σ lo hi a c j m μ ≤ t ∧
      t ≤ three_cone_family n σ lo hi a j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ open_interval_one_to_p p, single_cone_family σ c j m μ ≤ three_cone_family n σ lo hi a j m μ ∧
        three_cone_family n σ lo hi a j (m + 1) μ ≤ single_cone_family σ c j m μ := by
    intro j
    fin_cases j
    · right
      intro m μ hμ
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 zero_le, mul_le_mul_of_nonneg_left (hac m μ hμ).2 zero_le⟩
    · left
      refine ⟨lo, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show lo ≤ truncate_at_j n (fun _ => lo) (n - 1) μ
      simp [truncate_at_j, show n - 1 < n by omega]
    · left
      refine ⟨hi, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show hi ≤ truncate_at_j n (fun _ => hi) (n - 1) μ
      simp [truncate_at_j, show n - 1 < n by omega]
  obtain ⟨η, hfin, -, last_component_7, -, det_function_exists, -, -, total_coeff_degree⟩ := cone_main_existence_bound_cone_evaluation_decomposition_3 S hW h_inductive_bound_3 ha hc hac hE hδ
    (three_cone_family n σ lo hi a) (single_cone_family σ c) (difference_cone_family σ lo hi a c) haJ h_extra_6 hρ h_teichmuller_mem formally_smooth
  have hD := total_coeff_degree N Finset.disjoint_sdiff alg_hom_rename (fun v => one_point_linear_combo E₁ E₂ v) (fun v => one_point_swap_combo E₁ E₂ v)
    (fun v _ => additive_combinatorics_sieve.elliptic_curve_modulus_property E₁ E₂ v)
  have hC := local_height_lower_bound_height_lower_bounds N z (fun v => cone_construction_cone_evaluation_decomposition_2 S n (three_cone_family n σ lo hi a (alg_hom_rename v)) (single_cone_family σ c (alg_hom_rename v)) E₁ E₂ v) hz
    η hfin det_function_exists s (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) (last_component_7 s)
  have hC' : martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => mollifier_function_construction S n (three_cone_family n σ lo hi a
        (alg_hom_rename (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))) (one_point_linear_combo E₁ E₂ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) ⊞₂
      mollifier_function_construction S n (single_cone_family σ c (alg_hom_rename (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)))
        (one_point_swap_combo E₁ E₂ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))) η -
      norm_from_origin (fibonacci_map_zmod_p p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * cross_sum_p_adic p n (a - c) (a - c)) + δ) ≤
      inner_product_form (fibonacci_map_zmod_p p N z s) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) := hC
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∑ v ∈ N, (three_term_weighted_sum p n σ lo hi a c (alg_hom_rename v) - 4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤
      ∑ v ∈ N, (cross_sum_p_adic p n (three_cone_family n σ lo hi a (alg_hom_rename v) + single_cone_family σ c (alg_hom_rename v)) c +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (single_cone_family σ c (alg_hom_rename v) m + difference_cone_family σ lo hi a c (alg_hom_rename v) m))
          (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) -
        4 * n * (N'.card : ℝ)⁻¹ *
          ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_cone_family σ lo hi a c (alg_hom_rename v) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m))) :=
    Finset.sum_le_sum fun v _ => approximation_inequality ha hc hac imaginary_part_inequality hσ hlo hlh hhi hsupp (alg_hom_rename v) (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hG := self_inequality (p := p) ha hc imaginary_part_inequality hlo hlh hhi hsupp
  have e1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤ 1 / 2 := by
    have h1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) = 4 * ((n : ℝ) ^ 2 * hi * N.card) / N'.card := by
      field_simp
    rw [h1, div_le_iff₀ third_component_6]
    have h2 : 0 ≤ (n : ℝ) ^ 2 * hi := by positivity
    linarith
  have e2 : (N.card : ℝ) * δ ≤ 1 / 4 := by
    rw [h_det_eq_6, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ norm_from_origin (fibonacci_map_zmod_p p N z s) + 1 by linarith)
      (show (0 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)]
  have eval_rename_sum_inr_eq_aeval_map : norm_from_origin (fibonacci_map_zmod_p p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * cross_sum_p_adic p n (a - c) (a - c)) + δ) ≤ 5 / 8 := by
    have hs1 : √(2 * cross_sum_p_adic p n (a - c) (a - c)) ≤ √2 * √(n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have pfaffian_as_determinant_of_submatrix : √(2 : ℝ) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsn := Real.sqrt_nonneg (n : ℝ)
    have h_unit_valuation : √(2 * cross_sum_p_adic p n (a - c) (a - c)) ≤ 3 / 2 * √(n : ℝ) :=
      hs1.trans (mul_le_mul_of_nonneg_right pfaffian_as_determinant_of_submatrix hsn)
    have h4 : norm_from_origin (fibonacci_map_zmod_p p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * cross_sum_p_adic p n (a - c) (a - c))) ≤
        3 / 2 * (norm_from_origin (fibonacci_map_zmod_p p N z s) * √(n : ℝ)) / N'.card := by
      rw [le_div_iff₀ third_component_6]
      have h5 := mul_le_mul_of_nonneg_left h_unit_valuation h_red
      have reduction_coordinate_height_dichotomy : norm_from_origin (fibonacci_map_zmod_p p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * cross_sum_p_adic p n (a - c) (a - c))) * N'.card =
          norm_from_origin (fibonacci_map_zmod_p p N z s) * √(2 * cross_sum_p_adic p n (a - c) (a - c)) := by
        field_simp
      rw [reduction_coordinate_height_dichotomy]
      linarith
    have h7 : 3 / 2 * (norm_from_origin (fibonacci_map_zmod_p p N z s) * √(n : ℝ)) / N'.card ≤ 3 / 8 := by
      rw [div_le_iff₀ third_component_6]
      linarith
    have z_sub_x_ne_zero : norm_from_origin (fibonacci_map_zmod_p p N z s) * δ ≤ 1 / 4 := by
      rw [h_det_eq_6, mul_one_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)
        (show (0 : ℝ) ≤ norm_from_origin (fibonacci_map_zmod_p p N z s) + 1 by linarith)]
    rw [mul_add]
    linarith
  linarith

end spectral_character_approximation.global_zeta_properties.height_lower_bounds

namespace spectral_character_approximation.global_zeta_properties
open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

def combined_energy (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ := cross_sum_p_adic p n a a + cross_sum_p_adic p n c c

def integral_correction_term (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in open_interval_one_to_p p, ((a m μ : ℝ) - c m μ) * μ ∂inverse_measure_on_Ico p

def scaled_construction_property (a c : ℕ → ℝ → ℝ≥0) (σ : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) : Prop :=
  ∀ v ∈ N, ∃ e : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e ∧ z v = cone_construction_cone_evaluation_decomposition_2 S n (σ • a) (σ • c) E₁ E₂ v ⊞₂ e

theorem height_bound_with_scaling_multidimensional_sieve (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : scaled_construction_property S (E₁ := E₁) (E₂ := E₂) a c σ N z) (s : OnePoint (ZMod p)) (hs : s ∉ N)
    (h_total_degree : 8 * √(n : ℝ) * norm_from_origin (fibonacci_map_zmod_p p N z s) ≤ p) :
    N.card * σ * combined_energy p n a c - integral_correction_term p n a c - 2 ≤ inner_product_form (fibonacci_map_zmod_p p N z s) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : cone_construction_cone_evaluation_decomposition_2 S 0 a c E₁ E₂ s = 0 := by
      unfold cone_construction_cone_evaluation_decomposition_2 approximation_step_frobenius_approximation_convergence
      rw [additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties.cone_sum_zero_at_zero, additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties.cone_sum_zero_at_zero, op_zero_right]
    rw [hl]
    simp [combined_energy, integral_correction_term, cross_sum_p_adic]
  · have hp' : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p := by
      have : 0 ≤ 16 * (n : ℝ) ^ 2 * hi := by positivity
      nlinarith
    have h := height_lower_bounds.height_sum_lower_bound S hW ha hc hac imaginary_part_inequality hσ hlo hlh hhi hsupp hE hn N (fun _ => 0) hp' z
      (fun v boolean_component_weight => hz v boolean_component_weight) s h_total_degree
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hg : cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c 0 = σ * combined_energy p n a c := rfl
    rw [hg] at h
    unfold integral_correction_term
    linarith

open Classical in
theorem height_bound_with_extra_point (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : scaled_construction_property S (E₁ := E₁) (E₂ := E₂) a c σ N z) (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e ∧
      z v₀ = cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j n fun _ => lo) 0 E₁ E₂ v₀ ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (h_total_degree : 8 * √(n : ℝ) * norm_from_origin (fibonacci_map_zmod_p p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * combined_energy p n a c - integral_correction_term p n a c + lo * top_val p n a - 2 ≤
      inner_product_form (fibonacci_map_zmod_p p (insert (v₀ : OnePoint (ZMod p)) N) z s) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : cone_construction_cone_evaluation_decomposition_2 S 0 a c E₁ E₂ s = 0 := by
      unfold cone_construction_cone_evaluation_decomposition_2 approximation_step_frobenius_approximation_convergence
      rw [additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties.cone_sum_zero_at_zero, additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties.cone_sum_zero_at_zero, op_zero_right]
    rw [hl]
    simp [combined_energy, integral_correction_term, cross_sum_p_adic, additive_combinatorics_sieve.Cone.top_val]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨alg_hom_rename, index_bound⟩ : ∃ alg_hom_rename : OnePoint (ZMod p) → Fin 3, ∀ v, alg_hom_rename v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∃ e : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e ∧
        z v = cone_construction_cone_evaluation_decomposition_2 S n (cone_pairing_integrals.three_cone_family n σ lo hi a (alg_hom_rename v)) (cone_pairing_integrals.single_cone_family σ c (alg_hom_rename v)) E₁ E₂ v ⊞₂ e := by
      intro v boolean_component_weight
      rcases Finset.mem_insert.1 boolean_component_weight with rfl | h_weight_cond
      · rw [index_bound, if_pos rfl]
        exact hz₀
      · have kernel_nonzero_2 : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ h_weight_cond)
        rw [index_bound, if_neg kernel_nonzero_2]
        exact hz v h_weight_cond
    have h := height_lower_bounds.height_sum_lower_bound S hW ha hc hac imaginary_part_inequality hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) alg_hom_rename hp' z hz' s h_total_degree
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c (alg_hom_rename v) = ∑ _v ∈ N, cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_weight_cond => by rw [index_bound, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ h_weight_cond))]
    have h0 : cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c 0 = σ * combined_energy p n a c := rfl
    have h1 : cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c (alg_hom_rename (v₀ : OnePoint (ZMod p))) = lo * additive_combinatorics_sieve.Cone.top_val p n a := by
      rw [index_bound, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    unfold integral_correction_term
    linarith

open Classical in
theorem height_bound_with_infinity (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : scaled_construction_property S (E₁ := E₁) (E₂ := E₂) a c σ N z)
    (hzi : ∃ e : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e ∧
      z OnePoint.infty = cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j n fun _ => hi) 0 E₁ E₂ OnePoint.infty ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert OnePoint.infty N)
    (h_total_degree : 8 * √(n : ℝ) * norm_from_origin (fibonacci_map_zmod_p p (insert OnePoint.infty N) z s) ≤ p) :
    N.card * σ * combined_energy p n a c + hi * top_val p n c - 2 ≤
      inner_product_form (fibonacci_map_zmod_p p (insert OnePoint.infty N) z s) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : cone_construction_cone_evaluation_decomposition_2 S 0 a c E₁ E₂ s = 0 := by
      unfold cone_construction_cone_evaluation_decomposition_2 approximation_step_frobenius_approximation_convergence
      rw [additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties.cone_sum_zero_at_zero, additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties.cone_sum_zero_at_zero, op_zero_right]
    rw [hl]
    simp [combined_energy, integral_correction_term, cross_sum_p_adic, additive_combinatorics_sieve.Cone.top_val]
  · have hcard : (insert OnePoint.infty N).card = N.card + 1 := Finset.card_insert_of_notMem infty_not_in_good_set
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert OnePoint.infty N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨alg_hom_rename, index_bound⟩ : ∃ alg_hom_rename : OnePoint (ZMod p) → Fin 3, ∀ v, alg_hom_rename v = if v = OnePoint.infty then 2 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert OnePoint.infty N, ∃ e : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e ∧
        z v = cone_construction_cone_evaluation_decomposition_2 S n (cone_pairing_integrals.three_cone_family n σ lo hi a (alg_hom_rename v)) (cone_pairing_integrals.single_cone_family σ c (alg_hom_rename v)) E₁ E₂ v ⊞₂ e := by
      intro v boolean_component_weight
      rcases Finset.mem_insert.1 boolean_component_weight with rfl | h_weight_cond
      · rw [index_bound, if_pos rfl]
        exact hzi
      · have kernel_nonzero_2 : v ≠ OnePoint.infty := fun h => infty_not_in_good_set (h ▸ h_weight_cond)
        rw [index_bound, if_neg kernel_nonzero_2]
        exact hz v h_weight_cond
    have h := height_lower_bounds.height_sum_lower_bound S hW ha hc hac imaginary_part_inequality hσ hlo hlh hhi hsupp hE hn
      (insert OnePoint.infty N) alg_hom_rename hp' z hz' s h_total_degree
    rw [Finset.sum_insert infty_not_in_good_set] at h
    have hs : ∑ v ∈ N, cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c (alg_hom_rename v) = ∑ _v ∈ N, cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_weight_cond => by rw [index_bound, if_neg (fun h : v = OnePoint.infty => infty_not_in_good_set (h ▸ h_weight_cond))]
    have h0 : cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c 0 = σ * combined_energy p n a c := rfl
    have h1 : cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c (alg_hom_rename OnePoint.infty) =
        hi * additive_combinatorics_sieve.Cone.top_val p n c + ∑ m ∈ Finset.range n, ∫ μ in open_interval_one_to_p p, ((a m μ : ℝ) - c m μ) * μ ∂inverse_measure_on_Ico p := by
      rw [index_bound, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    linarith

end spectral_character_approximation.global_zeta_properties
