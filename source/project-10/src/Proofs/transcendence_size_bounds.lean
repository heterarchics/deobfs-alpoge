import Proofs.parametrization_transfer
import Proofs.graded_ideal_witt_constructions
import Proofs.weight_submodule_monotone

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable [size_bound_class]

section arith

theorem sz_at_least_two (k : ℕ) : 2 ≤ size_bound_class.sz k := by have := size_bound_class.sigma_tendsto_at_top k; omega

theorem cubic_lower_bound_hilbert_nullstellensatz_core (k : ℕ) : 36 * k ^ 3 ≤ size_bound_class.sz k := by have := size_bound_class.sigma_tendsto_at_top k; omega

private theorem positivity_hilbert_nullstellensatz_core (k : ℕ) : (0 : ℝ) < size_bound_class.sz k := by
  have := sz_at_least_two k
  exact_mod_cast (show 0 < size_bound_class.sz k by omega)

theorem ratio_three_k_over_sz_le_w {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / size_bound_class.sz k ≤ inverse_twelve_k_sq k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ size_bound_class.sz k := by exact_mod_cast cubic_lower_bound_hilbert_nullstellensatz_core k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h_r_nonneg := positivity_hilbert_nullstellensatz_core k
  have transfer_prop_a : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [inverse_twelve_k_sq, div_le_div_iff₀ h_r_nonneg transfer_prop_a]
  nlinarith

theorem positive_transcendence_size_parameter {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < base_scale_factor k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < k_sq_plus_k_hilbert_nullstellensatz_core k := by unfold k_sq_plus_k_hilbert_nullstellensatz_core; positivity
  have he : 0 < inverse_twelve_k_sq k := by unfold inverse_twelve_k_sq; positivity
  have hc : 0 < geometric_decay_term_power_sum_bounds k s 1 := by
    unfold geometric_decay_term_power_sum_bounds
    rw [if_neg one_ne_zero]
    positivity
  unfold base_scale_factor
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem component_le_one (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (l : ι) : (normalized_index_value x l : ℝ) ≤ 1 := by
  have h2 := sz_at_least_two k
  have hx : (x.1 l : ℕ) < size_bound_class.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ size_bound_class.sz k := max_le h2 hx.le
  simp only [normalized_index_value, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (positivity_hilbert_nullstellensatz_core k)]
  exact_mod_cast hle

private theorem le_one_transcendence_size_parameter (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (l : diagram_energy_bounds ι κ φ s) : (node_scale_map x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact component_le_one x l
  · simp [node_scale_map]
  · simp [node_scale_map]
  · exact component_le_one x l
  · simp [node_scale_map]

theorem inl_eq (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (i : Fin s) (l : ι) : (indicator_weight_hilbert_nullstellensatz_core κ x i (.inl l) : ℝ) = normalized_index_value x l := by
  have hT : (Sum.inl l : diagram_energy_bounds ι κ φ s) ∈ prefix_filter_set κ i := by simp [prefix_filter_set]
  simp only [indicator_weight_hilbert_nullstellensatz_core, hT, ↓reduceIte]
  rfl

theorem le_transcendence_size_parameter_2 (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (i : Fin s) (l : diagram_energy_bounds ι κ φ s) :
    (indicator_weight_hilbert_nullstellensatz_core κ x i l : ℝ) ≤ indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i) l := by
  by_cases h : l ∈ prefix_filter_set κ i
  · simp only [indicator_weight_hilbert_nullstellensatz_core, indicator_function_graded_ideal_witt_constructions, h, ↓reduceIte]
    exact le_one_transcendence_size_parameter x l
  · simp [indicator_weight_hilbert_nullstellensatz_core, indicator_function_graded_ideal_witt_constructions, h]

theorem add_constant_transcendence_size_parameter {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : grid_index_type dep) :
    dual_vector_sum_formula p (fun l => τ l + c) b = dual_vector_sum_formula p τ b + c * dual_vector_sum_formula p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [dual_vector_sum_formula]
  | add a b ha hb =>
    rw [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, ha, hb]; ring
  | single v e =>
    simp only [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem injective_transcendence_size_parameter : Function.Injective (embed_bounded_vector (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) => u.1) h
  simp only [embed_bounded_vector, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem mapDomain_2 (ω : diagram_energy_bounds ι κ φ s → ℝ) (b : grid_index_type (fun _ : ι => n)) :
    dual_vector_sum_formula p ω (Finsupp.mapDomain (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n) b) = dual_vector_sum_formula p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [dual_vector_sum_formula]
  | add a b ha hb => rw [Finsupp.mapDomain_add, weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [dual_vector_sum_formula, Finsupp.weight_single]
    rfl

theorem membership_transfer_transcendence_size_parameter {ω : diagram_energy_bounds ι κ φ s → ℝ} {γ : ℝ} {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)}
    (h : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => ω (.inl l)) γ) :
    pair_shift (κ := κ) (φ := φ) (s := s) p n P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  change a ∈ (rename (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injective_transcendence_size_parameter] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [mapDomain_2]
  exact mem_closed_sublevel_iff.1 h b hb

theorem product_in_valuation_ring_witt_valuation_ring_filtration {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → computable_with_exp_bound K dep), (∀ a, Q a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) → ∏ a, Q a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h 0) (product_in_valuation_ring_witt_valuation_ring_filtration m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem product_in_ideal_class_holds : product_in_ideal_class_ideal_membership_bounds := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N h_good_regime hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, h_aeval_ne_zero_2⟩ := h_good_regime
  have h_size_param_nonneg : 0 ≤ normalized_coordinate_transcendence_size_parameter x i := by unfold normalized_coordinate_transcendence_size_parameter; positivity
  have h_ratio_bound_2 := ratio_three_k_over_sz_le_w hk
  have he : 0 ≤ inverse_twelve_k_sq k := by unfold inverse_twelve_k_sq; positivity
  have hfac : ∀ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (indicator_weight_hilbert_nullstellensatz_core κ x i l : ℝ)) (normalized_coordinate_transcendence_size_parameter x i) := by
    intro a
    apply membership_transfer_transcendence_size_parameter
    refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h1 : dual_vector_sum_formula p 1 b ≤ k := mem_closed_sublevel_iff.1 (hP a).1 b hb
    have h2 : dual_vector_sum_formula p τ b ≤ γ i := mem_closed_sublevel_iff.1 (hP a).2 b hb
    have hc : 0 ≤ inverse_twelve_k_sq k / k + 3 / size_bound_class.sz k := by unfold inverse_twelve_k_sq; positivity
    have h3 : (inverse_twelve_k_sq k / k + 3 / size_bound_class.sz k) * dual_vector_sum_formula p 1 b ≤ (inverse_twelve_k_sq k / k + 3 / size_bound_class.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have inv_k_sq_cancel : inverse_twelve_k_sq k / k * k = inverse_twelve_k_sq k := by field_simp
    have h_tower_rewrite : 3 / (size_bound_class.sz k : ℝ) * k = 3 * k / size_bound_class.sz k := by ring
    have h4 : (inverse_twelve_k_sq k / k + 3 / size_bound_class.sz k) * k = inverse_twelve_k_sq k + 3 * k / size_bound_class.sz k := by rw [add_mul, inv_k_sq_cancel, h_tower_rewrite]
    have h5 := h_aeval_ne_zero_2 i
    have key : dual_vector_sum_formula p (fun l => τ l + (inverse_twelve_k_sq k / k + 3 / size_bound_class.sz k)) b ≤ normalized_coordinate_transcendence_size_parameter x i := by
      rw [add_constant_transcendence_size_parameter]
      linarith
    refine (weighted_sum_monotone_in_weights (fun l => ?_) b).trans key
    show (indicator_weight_hilbert_nullstellensatz_core κ x i (.inl l) : ℝ) ≤ _
    rw [inl_eq]
    linarith [(hfτ l).2]
  have H_product_rule := product_in_valuation_ring_witt_valuation_ring_filtration m (fun a => pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := weight_submodule_polynomial_decomposition.norm_set_monotone_membership (le_transcendence_size_parameter_2 (κ := κ) x i) le_rfl hR
  have hmul := mul_mem_valuation_set_graded_ideal_witt_constructions_2 H_product_rule hR'
  have hθ := positive_transcendence_size_parameter s hk
  have h_pos_n : 0 < N := lt_of_lt_of_le (positivity_hilbert_nullstellensatz_core k) hN
  have filter_eval_clear_denominator := mul_le_mul_of_nonneg_right hm h_size_param_nonneg
  have theta_s_le_theta := mul_pos hθ h_pos_n
  refine mem_open_sublevel_iff.2 fun a ha => ?_
  have hd := mem_closed_sublevel_iff.1 hmul a ha
  unfold affine_bound_expr
  nlinarith

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
