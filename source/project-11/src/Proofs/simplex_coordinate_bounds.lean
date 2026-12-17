import Proofs.weighted_solution_construction
import Proofs.graded_ideal_witt_constructions
import Proofs.weight_submodule_monotone

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable [size_parameter_class]

section arith

private theorem floor_exp_lower_bound (k : ℕ) : 2 ≤ size_parameter_class.sz k := by have := size_parameter_class.lam_ge_100 k; omega

private theorem sz_cubic_lower_bound (k : ℕ) : 36 * k ^ 3 ≤ size_parameter_class.sz k := by have := size_parameter_class.lam_ge_100 k; omega

private theorem sz_positive_combinatorial_weight_encoding (k : ℕ) : (0 : ℝ) < size_parameter_class.sz k := by
  have := floor_exp_lower_bound k
  exact_mod_cast (show 0 < size_parameter_class.sz k by omega)

private theorem linear_over_sz_upper_bound {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / size_parameter_class.sz k ≤ tower_double_exp_bound.inv_twelve_k_sq
    k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ size_parameter_class.sz k := by exact_mod_cast sz_cubic_lower_bound k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h_r_nonneg := sz_positive_combinatorial_weight_encoding k
  have transfer_prop_a : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [tower_double_exp_bound.inv_twelve_k_sq, div_le_div_iff₀ h_r_nonneg transfer_prop_a]
  nlinarith

private theorem positive_combinatorial_weight_encoding_3 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < tower_double_exp_bound.base_weight k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates k := by unfold tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates; positivity
  have he : 0 < tower_double_exp_bound.inv_twelve_k_sq k := by unfold tower_double_exp_bound.inv_twelve_k_sq; positivity
  have hc : 0 < tower_double_exp_bound.geometric_term k s 1 := by
    unfold tower_double_exp_bound.geometric_term
    rw [if_neg one_ne_zero]
    positivity
  unfold tower_double_exp_bound.base_weight
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem coordinate_le_one (x : encoding_tuple_type ι φ s k) (l : ι) : (normalized_vertex_weight x l : ℝ) ≤ 1 :=
    by
  have h2 := floor_exp_lower_bound k
  have hx : (x.1 l : ℕ) < size_parameter_class.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ size_parameter_class.sz k := max_le h2 hx.le
  simp only [normalized_vertex_weight, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (sz_positive_combinatorial_weight_encoding k)]
  exact_mod_cast hle

private theorem extended_coordinate_le_one (x : encoding_tuple_type ι φ s k) (l : tower_double_exp_bound.entropy_method_data ι κ φ s) :
    (vertex_weight_fn x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact coordinate_le_one x l
  · simp [vertex_weight_fn]
  · simp [vertex_weight_fn]
  · exact coordinate_le_one x l
  · simp [vertex_weight_fn]

private theorem coordinate_inl_eq (x : encoding_tuple_type ι φ s k) (i : Fin s) (l : ι) : (indicator_weight_combinatorial_weight_encoding κ x i
    (.inl l) : ℝ) = normalized_vertex_weight x l := by
  have hT : (Sum.inl l : tower_double_exp_bound.entropy_method_data ι κ φ s) ∈ tower_double_exp_bound.filtered_prefix_subset κ i :=
      by simp [tower_double_exp_bound.filtered_prefix_subset]
  simp only [indicator_weight_combinatorial_weight_encoding, hT, ↓reduceIte]
  rfl

private theorem coordinate_le_weighted_bound (x : encoding_tuple_type ι φ s k) (i : Fin s) (l : tower_double_exp_bound.entropy_method_data ι κ φ s) :
    (indicator_weight_combinatorial_weight_encoding κ x i l : ℝ) ≤ indicator_function_graded_ideal_witt_constructions (tower_double_exp_bound.filtered_prefix_subset κ i) l := by
  by_cases h : l ∈ tower_double_exp_bound.filtered_prefix_subset κ i
  · simp only [indicator_weight_combinatorial_weight_encoding, indicator_function_graded_ideal_witt_constructions, h, ↓reduceIte]
    exact extended_coordinate_le_one x l
  · simp [indicator_weight_combinatorial_weight_encoding, indicator_function_graded_ideal_witt_constructions, h]

private theorem weight_shift_additive {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : grid_index_type dep) :
    field_extension_degree p (fun l => τ l + c) b = field_extension_degree p τ b + c * field_extension_degree p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [field_extension_degree]
  | add a b ha hb =>
    rw [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, ha, hb]; ring
  | single v e =>
    simp only [field_extension_degree, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
private theorem embedding_map_is_injective : Function.Injective (tower_double_exp_bound.embed_indexed_object (ι := ι) (κ := κ) (φ := φ)
    (s := s) n) :=
    by
  intro v w h
  have h' := congrArg (fun u : tree_node_tree_pullback_submodule (tower_double_exp_bound.color_assignment ι κ φ n s) => u.1) h
  simp only [tower_double_exp_bound.embed_indexed_object, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

private theorem integral_map_domain_eq_inl (ω : tower_double_exp_bound.entropy_method_data ι κ φ s → ℝ) (b : grid_index_type (fun _ : ι => n)) :
    field_extension_degree p ω (Finsupp.mapDomain (tower_double_exp_bound.embed_indexed_object (κ := κ) (φ := φ) (s := s) n) b) = field_extension_degree p
                           (fun l => ω
                           (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [field_extension_degree]
  | add a b ha hb => rw [Finsupp.mapDomain_add, weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [field_extension_degree, Finsupp.weight_single]
    rfl

private theorem mem_valuation_set_transfer {ω : tower_double_exp_bound.entropy_method_data ι κ φ s → ℝ} {γ : ℝ} {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (fun _ : ι => n)}
    (h : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => ω (.inl l)) γ) :
    tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (tower_double_exp_bound.color_assignment ι κ φ n s)
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  change a ∈ (rename (tower_double_exp_bound.embed_indexed_object (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective embedding_map_is_injective] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [integral_map_domain_eq_inl]
  exact mem_closed_sublevel_iff.1 h b hb

private theorem product_in_valued_set {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ}
    {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → computable_with_exp_bound K dep), (∀ a, Q a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) → ∏ a, Q a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h 0) (product_in_valued_set m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem auxiliary_ideal_membership_main_result : auxiliary_ideal_membership := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N h_good_regime hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, h_aeval_ne_zero_3⟩ := h_good_regime
  have h_size_param_nonneg : 0 ≤ normalized_layer_value x i := by unfold normalized_layer_value; positivity
  have h_ratio_bound_2 := linear_over_sz_upper_bound hk
  have he : 0 ≤ tower_double_exp_bound.inv_twelve_k_sq k := by unfold tower_double_exp_bound.inv_twelve_k_sq; positivity
  have hfac : ∀ a, tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (tower_double_exp_bound.color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (indicator_weight_combinatorial_weight_encoding κ x i l : ℝ))
                                                            (normalized_layer_value x i) := by
    intro a
    apply mem_valuation_set_transfer
    refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h1 : field_extension_degree p 1 b ≤ k := mem_closed_sublevel_iff.1 (hP a).1 b hb
    have h2 : field_extension_degree p τ b ≤ γ i := mem_closed_sublevel_iff.1 (hP a).2 b hb
    have hc : 0 ≤ tower_double_exp_bound.inv_twelve_k_sq k / k + 3 / size_parameter_class.sz k :=
        by unfold tower_double_exp_bound.inv_twelve_k_sq; positivity
    have h3 : (tower_double_exp_bound.inv_twelve_k_sq k / k + 3 / size_parameter_class.sz k) * field_extension_degree p 1 b ≤ (tower_double_exp_bound.inv_twelve_k_sq k / k +
        3 / size_parameter_class.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have inv_k_sq_cancel : tower_double_exp_bound.inv_twelve_k_sq k / k * k = tower_double_exp_bound.inv_twelve_k_sq k := by field_simp
    have h_tower_rewrite : 3 / (size_parameter_class.sz k : ℝ) * k = 3 * k / size_parameter_class.sz k := by ring
    have h4 : (tower_double_exp_bound.inv_twelve_k_sq k / k + 3 / size_parameter_class.sz k) * k = tower_double_exp_bound.inv_twelve_k_sq k + 3 * k /
        size_parameter_class.sz k := by rw [add_mul, inv_k_sq_cancel, h_tower_rewrite]
    have h5 := h_aeval_ne_zero_3 i
    have key : field_extension_degree p
        (fun l => τ l + (tower_double_exp_bound.inv_twelve_k_sq k / k + 3 / size_parameter_class.sz k)) b ≤ normalized_layer_value x i := by
      rw [weight_shift_additive]
      linarith
    refine (weighted_sum_monotone_in_weights (fun l => ?_) b).trans key
    show (indicator_weight_combinatorial_weight_encoding κ x i (.inl l) : ℝ) ≤ _
    rw [coordinate_inl_eq]
    linarith [(hfτ l).2]
  have H_product_rule := product_in_valued_set m
      (fun a => tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := weight_submodule_polynomial_decomposition.ball_monotone_membership (coordinate_le_weighted_bound (κ := κ) x i) le_rfl hR
  have hmul := mul_mem_valuation_set_graded_ideal_witt_constructions_2 H_product_rule hR'
  have hθ := positive_combinatorial_weight_encoding_3 s hk
  have h_pos_n : 0 < N := lt_of_lt_of_le (sz_positive_combinatorial_weight_encoding k) hN
  have filter_eval_clear_denominator := mul_le_mul_of_nonneg_right hm h_size_param_nonneg
  have theta_s_le_theta := mul_pos hθ h_pos_n
  refine mem_open_sublevel_iff.2 fun a ha => ?_
  have hd := mem_closed_sublevel_iff.1 hmul a ha
  unfold tower_double_exp_bound.affine_coefficient_sum
  nlinarith

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
