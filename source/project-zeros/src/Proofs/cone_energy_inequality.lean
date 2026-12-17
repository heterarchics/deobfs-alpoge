module
public import Proofs.cone_partition_integral
public import Proofs.cone_volume_lower_bound
public import Proofs.integral_cone_partition
public import Proofs.cone_sum_integral_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem cone_main_energy_inequality (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : decreasing_truncated_sequence_prop n A)
    (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ open_interval_one_to_p p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (lift_to_q_module_via_pi vec_to_int ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, decreasing_truncated_sequence_prop n (lift_to_q_module_via_pi j)) (h_extra_6 : ∀ j, decreasing_truncated_sequence_prop n (vec_to_int j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ open_interval_one_to_p p, (ρ j m μ : ℝ) ≤ μ)
    (h_teichmuller_mem : ∀ j m, ∀ μ ∈ open_interval_one_to_p p, C m μ < A m μ → vec_to_int j m μ + ρ j m μ ≤ lift_to_q_module_via_pi j m μ)
    (formally_smooth : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ open_interval_one_to_p p, ρ j m μ ≤ t ∧ t ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ open_interval_one_to_p p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), good_partition_def p δ' (cone_indicator_function p n A C ρ) U →
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (alg_hom_rename : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → product_finite_type → ZMod (p ^ n)), (∀ v ∈ N, cone_relation E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (cross_sum_p_adic p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) C +
            ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int (alg_hom_rename v) m + ρ (alg_hom_rename v) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (ρ (alg_hom_rename v) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in open_interval_one_to_p p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p - N.card * δ ≤
        martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p))
          (fun v => mollifier_function_construction S n (lift_to_q_module_via_pi (alg_hom_rename (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))) (L (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) ⊞₂
            mollifier_function_construction S n (vec_to_int (alg_hom_rename (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))) (L' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))) (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂) := by
  obtain ⟨integral_element_in_integral_closure_valuation_integral_closure, hBA⟩ := hA.2.1
  choose centralizer_extension hBc using fun j => (h_extra_6 j).2.1
  set h_linear_comb : ℝ≥0 := ∑ j, centralizer_extension j with h_weight_sum_4
  have h_bound_cj : ∀ j m μ, vec_to_int j m μ ≤ h_linear_comb := fun j m μ =>
    (hBc j m μ).trans (Finset.single_le_sum (f := centralizer_extension) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Λ : ℝ := (inverse_measure_on_Ico p).real Set.univ with lambda_def
  have h_norm_nonzero : 0 ≤ Λ := measureReal_nonneg
  have from_membership : (1 : ℝ) ≤ N'.card := by exact_mod_cast (show 1 ≤ N'.card by omega)
  have hε0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  have epsilon_minus_one_mem : (N'.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ from_membership
  set dimension_equals_height : ℝ := (1 + 4 * n) * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure * p) + (2 * n + 3) * integral_element_in_integral_closure_valuation_integral_closure * p ^ 2 with h_dimension_def
  set coproduct_type : ℝ := n * (h_linear_comb * p * Λ + dimension_equals_height * Λ) with hensel_lift_def
  have h_bound_product : 0 ≤ coproduct_type := by positivity
  refine ⟨δ / (coproduct_type + 1), by positivity, fun δ' delta_nonneg h_delta_bound_8 ι _ U hU N hNN' alg_hom_rename L L' h_val_bound_9 => ?_⟩
  have h_sum_bound_3 : δ' * coproduct_type ≤ δ := by
    calc δ' * coproduct_type ≤ δ / (coproduct_type + 1) * coproduct_type := mul_le_mul_of_nonneg_right h_delta_bound_8 h_bound_product
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  obtain ⟨hpos, hUI, hγ⟩ := support_properties (A := A) (C := C) (n := n) hU
  have hφ := cone_measure_construction hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have complex_structure_sq : ∀ μ ∈ open_interval_one_to_p p, 1 < μ ∧ μ < p := fun μ hμ => by
    rw [hW.1 p] at hμ
    exact hμ
  have h_support_measurable : MeasurableSet (open_interval_one_to_p p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hinv : ∀ v, Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) = v := fun v =>
    Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective v
  unfold cone_construction_cone_partition_and_integral_bounds
  refine le_trans ?_ ((cone_main_existence_and_bound S hW hN' hE hU.1 hU.2.1 hUI (infimum_ratio_def n U A C) hγ hφ).2.2.2
    (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) _)
  set build_matrix_field : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' with h_func_def
  set phi_psi_lie_bracket : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q =>
    cross_sum_p_adic p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) (truncate_at_j q.1 (combined_subspace (U q.2))) +
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int (alg_hom_rename v) q.1)) (combined_subspace (U q.2)) +
      ((⨅ μ : U q.2, ρ (alg_hom_rename v) q.1 μ : ℝ≥0) : ℝ) * integral_single p (combined_subspace (U q.2)) * build_matrix_field with h_integral_def
  have h_finite_set_3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (infimum_ratio_def n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, phi_psi_lie_bracket v q - inner_product_module_map_teichmuller p (combined_subspace (U q.2)) (combined_subspace (U q.2))) ≤
        (infimum_ratio_def n U A C q.1 q.2 : ℝ) * martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p))
          (fun v => mollifier_function_construction S n (lift_to_q_module_via_pi (alg_hom_rename (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)))
              (L (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) ⊞₂
            mollifier_function_construction S n (vec_to_int (alg_hom_rename (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)))
              (L' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))) (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂) := by
    rintro ⟨m, i⟩ hq
    have hm : m < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ infimum_ratio_def n U A C m i from zero_le) with h0 | h_diag_im_lower_bound
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    unfold martingale_type_via_monotone_linear_growth.divisibility_relation
    rw [Finset.sum_map]
    have main_theorem_assembly_3 := cone_variance_upper_bound S hW (hU.1 i) (hUI i) hm hN' hE (E₁ := E₁) (E₂ := E₂)
    have hκ : 0 ≤ inner_product_module_map_teichmuller p (combined_subspace (U i)) (combined_subspace (U i)) :=
      integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have h_c_bound_3 : (cone_normalized_average S n N' (U i) m E₁ E₂).sup_value ≤ inner_product_module_map_teichmuller p (combined_subspace (U i)) (combined_subspace (U i)) := by
      refine main_theorem_assembly_3.trans ?_
      nlinarith
    have boolean_component_weight : ∀ v ∈ N, phi_psi_lie_bracket v (m, i) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v)
        (mollifier_function_construction S n (lift_to_q_module_via_pi (alg_hom_rename (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v))))
            (L (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v))) ⊞₂
          mollifier_function_construction S n (vec_to_int (alg_hom_rename (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v))))
            (L' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v))))
        (cone_normalized_average S n N' (U i) m E₁ E₂) := by
      intro v boolean_component_weight
      rw [hinv v]
      obtain ⟨lo, hlo, h_ideal_factor⟩ := hU.2.2.2.1 i
      refine cone_sup_lower_bound S hW hN' hE (hU.1 i) (hUI i) hlo delta_nonneg.le h_ideal_factor hm
        (Finset.disjoint_left.1 hNN' boolean_component_weight) (h_val_bound_9 v boolean_component_weight) (haJ _) (h_extra_6 _)
        (fun μ hμ => (hρ _ _).2 μ (hUI i hμ)) (fun μ hμ => ?_) ?_
      · refine h_teichmuller_mem _ m μ (hUI i hμ) ?_
        have h1 := lower_bound_A_minus_C (A := A) (C := C) (U := U) hm hμ (hpos i μ hμ)
        have h2 : 0 < infimum_ratio_def n U A C m i * μ.toNNReal :=
          mul_pos h_diag_im_lower_bound (Real.toNNReal_pos.2 (hpos i μ hμ))
        exact tsub_pos_iff_lt.1 (h2.trans_le h1)
      · rcases formally_smooth (alg_hom_rename v) with ⟨t, ht⟩ | hint
        · exact Or.inl ⟨t, fun μ hμ => ht m μ hμ⟩
        · exact Or.inr hint
    have := Finset.sum_le_sum boolean_component_weight
    simp only [phi_psi_lie_bracket] at this ⊢
    linarith
  have hcst : ∑ v ∈ N, cross_sum_p_adic p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) (corrected_coefficient_def n U A C) ≤
      martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p))
          (fun v => mollifier_function_construction S n (lift_to_q_module_via_pi (alg_hom_rename (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)))
              (L (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) ⊞₂
            mollifier_function_construction S n (vec_to_int (alg_hom_rename (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)))
              (L' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)))
        (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (cone_construction_cone_evaluation_decomposition_2 S n (corrected_coefficient_def n U A C) (corrected_coefficient_def n U A C) E₁ E₂
          ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [martingale_type_via_monotone_linear_growth.energy_of_embedded, Finset.sum_map]
    refine Finset.sum_le_sum fun v boolean_component_weight => ?_
    simp only [hinv v]
    have h := cone_sup_lower_bound_general S (haJ (alg_hom_rename v)) (h_extra_6 (alg_hom_rename v)) hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE (h_val_bound_9 v boolean_component_weight)
      ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (lift_to_q_module_via_pi (alg_hom_rename v) m ⊓ vec_to_int (alg_hom_rename v) m))
        (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (corrected_coefficient_def n U A C m - corrected_coefficient_def n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [inner_product_module_map_teichmuller, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]
    linarith
  have h_surj_10 : ∀ v ∈ N,
      cross_sum_p_adic p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) C +
          ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int (alg_hom_rename v) m + ρ (alg_hom_rename v) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) -
          4 * n * (N'.card : ℝ)⁻¹ *
            ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (ρ (alg_hom_rename v) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) ≤
        cross_sum_p_adic p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) (corrected_coefficient_def n U A C) +
          ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (infimum_ratio_def n U A C q.1 q.2 : ℝ) * phi_psi_lie_bracket v q + δ :=
    fun v _ => main_inequality_bound_cone_partition_and_integral_bounds hW hA hC hAC hBA h_bound_cj hρ delta_nonneg.le hU (alg_hom_rename v) (haJ (alg_hom_rename v)) (h_extra_6 (alg_hom_rename v)) hε0 epsilon_minus_one_mem h_sum_bound_3
  have h_red := cone_sum_integral_inequality hW hA hC hAC hU
  have hsum := Finset.sum_le_sum h_finite_set_3
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hswap : ∑ v ∈ N, ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (infimum_ratio_def n U A C q.1 q.2 : ℝ) * phi_psi_lie_bracket v q =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (infimum_ratio_def n U A C q.1 q.2 : ℝ) * ∑ v ∈ N, phi_psi_lie_bracket v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have almost_every := Finset.sum_le_sum h_surj_10
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap] at almost_every
  linarith

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
