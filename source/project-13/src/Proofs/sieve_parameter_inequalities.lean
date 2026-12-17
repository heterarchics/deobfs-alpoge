import Proofs.valid_weighted_assignment
import Proofs.graded_ideal_witt_constructions
import Proofs.weight_submodule_monotone

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable [size_parameter_class]

namespace negation_vector_bounds

theorem negation_vector_at_zero_is_zero : negation_vector 0 = 0 := by simp [negation_vector]

theorem opaque_function_log_bound (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    negation_vector (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have term_bradfo : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have nonvanishing_log_representation : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : negation_vector (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem sz_lower_bound_and_log_inequality {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : good_state_structure ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ size_parameter_class.sz k ∧ 2 / (size_parameter_class.sz k : ℝ) ≤ inverse_twelve_k_sq k / k ∧ inverse_twelve_k_sq k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((block_count_with_ceil (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
        inverse_twelve_k_sq k / k * size_parameter_class.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k_at_least_three : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : inverse_twelve_k_sq k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold inverse_twelve_k_sq; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h_sq_le_pow4 : 24 * (k:ℝ) ^ 3 ≤ size_parameter_class.sz k := by
    exact_mod_cast (show 24 * k ^ 3 ≤ size_parameter_class.sz k by have := size_parameter_class.lam_ge_100 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem a_le_t_minus_invR_times_J {a τ t e R J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) left_kernel_of_one_minus_eps
  linarith

theorem a_le_t_minus_invR_times_J_t_eq_one {a t R J : ℝ} (ht : t = 1) (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 left_kernel_of_one_minus_eps
  nlinarith

theorem two_a_le_t_minus_invR_times_J {a t R J : ℝ} (ht : t = 1) (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 left_kernel_of_one_minus_eps
  nlinarith

theorem Q_a_le_J {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (left_kernel_of_one_minus_eps : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem qa_le_j_from_constraints {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q')
    (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (left_kernel_of_one_minus_eps : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_r_nonneg : 0 < R := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by nlinarith
  have h_q_pos : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ h_q_pos h_r_nonneg]; nlinarith
  have h_coeff_eq_4 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 j_squared_eq_neg_one
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have reduction_coordinate_height_dichotomy : Q * R ≤ J := by nlinarith
  nlinarith

end negation_vector_bounds

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable [size_parameter_class]

section arith

theorem sz_at_least_two (k : ℕ) : 2 ≤ size_parameter_class.sz k := by have := size_parameter_class.lam_ge_100 k; omega

theorem sz_lower_bound_cubic_transcendence_size_parameter_2 (k : ℕ) : 36 * k ^ 3 ≤ size_parameter_class.sz k := by have := size_parameter_class.lam_ge_100 k; omega

private theorem sz_positive_transcendence_size_parameter_2 (k : ℕ) : (0 : ℝ) < size_parameter_class.sz k := by
  have := sz_at_least_two k
  exact_mod_cast (show 0 < size_parameter_class.sz k by omega)

theorem ratio_three_k_over_sz_le_w {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / size_parameter_class.sz k ≤ inverse_twelve_k_sq k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ size_parameter_class.sz k := by exact_mod_cast sz_lower_bound_cubic_transcendence_size_parameter_2 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h_r_nonneg := sz_positive_transcendence_size_parameter_2 k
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

theorem node_scale_factor_le_one (x : double_coset_submodule_action ι φ s k) (l : ι) : (normalized_index_value x l : ℝ) ≤ 1 := by
  have h2 := sz_at_least_two k
  have hx : (x.1 l : ℕ) < size_parameter_class.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ size_parameter_class.sz k := max_le h2 hx.le
  simp only [normalized_index_value, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (sz_positive_transcendence_size_parameter_2 k)]
  exact_mod_cast hle

private theorem inner_product_bound_by_size (x : double_coset_submodule_action ι φ s k) (l : diagram_energy_bounds ι κ φ s) : (node_scale_map x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact node_scale_factor_le_one x l
  · simp [node_scale_map]
  · simp [node_scale_map]
  · exact node_scale_factor_le_one x l
  · simp [node_scale_map]

theorem inl_eq (x : double_coset_submodule_action ι φ s k) (i : Fin s) (l : ι) : (indicator_weight_function_transcendence_size_parameter κ x i (.inl l) : ℝ) = normalized_index_value x l := by
  have hT : (Sum.inl l : diagram_energy_bounds ι κ φ s) ∈ prefix_filter_set κ i := by simp [prefix_filter_set]
  simp only [indicator_weight_function_transcendence_size_parameter, hT, ↓reduceIte]
  rfl

theorem le_transcendence_size_parameter_2 (x : double_coset_submodule_action ι φ s k) (i : Fin s) (l : diagram_energy_bounds ι κ φ s) :
    (indicator_weight_function_transcendence_size_parameter κ x i l : ℝ) ≤ indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i) l := by
  by_cases h : l ∈ prefix_filter_set κ i
  · simp only [indicator_weight_function_transcendence_size_parameter, indicator_function_graded_ideal_witt_constructions, h, ↓reduceIte]
    exact inner_product_bound_by_size x l
  · simp [indicator_weight_function_transcendence_size_parameter, indicator_function_graded_ideal_witt_constructions, h]

theorem add_constant_transcendence_size_parameter {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : grid_index_type dep) :
    degree_2 p (fun l => τ l + c) b = degree_2 p τ b + c * degree_2 p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb =>
    rw [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, ha, hb]; ring
  | single v e =>
    simp only [degree_2, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem injective_transcendence_size_parameter : Function.Injective (embed_bounded_vector (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) => u.1) h
  simp only [embed_bounded_vector, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem map_domain_finsupp_sum_eq_inl (ω : diagram_energy_bounds ι κ φ s → ℝ) (b : grid_index_type (fun _ : ι => n)) :
    degree_2 p ω (Finsupp.mapDomain (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n) b) =
             degree_2 p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb => rw [Finsupp.mapDomain_add, weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [degree_2, Finsupp.weight_single]
    rfl

theorem membership_transfer_transcendence_size_parameter {ω : diagram_energy_bounds ι κ φ s → ℝ} {γ : ℝ} {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)}
    (h : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => ω (.inl l)) γ) :
    pair_shift (κ := κ) (φ := φ) (s := s) p n P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  change a ∈ (rename (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injective_transcendence_size_parameter] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [map_domain_finsupp_sum_eq_inl]
  exact mem_closed_sublevel_iff.1 h b hb

theorem norm_ball_product {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → computable_with_exp_bound K dep), (∀ a, Q a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) → ∏ a, Q a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h 0) (norm_ball_product m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem product_in_ideal_class_transcendence_size_parameter : product_membership_in_module := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N h_good_regime hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, h_aeval_ne_zero_2⟩ := h_good_regime
  have h_size_param_nonneg : 0 ≤ normalized_coordinate_transcendence_size_parameter x i := by unfold normalized_coordinate_transcendence_size_parameter; positivity
  have h_ratio_bound_2 := ratio_three_k_over_sz_le_w hk
  have he : 0 ≤ inverse_twelve_k_sq k := by unfold inverse_twelve_k_sq; positivity
  have hfac : ∀ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (indicator_weight_function_transcendence_size_parameter κ x i l : ℝ)) (normalized_coordinate_transcendence_size_parameter x i) := by
    intro a
    apply membership_transfer_transcendence_size_parameter
    refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h1 : degree_2 p 1 b ≤ k := mem_closed_sublevel_iff.1 (hP a).1 b hb
    have h2 : degree_2 p τ b ≤ γ i := mem_closed_sublevel_iff.1 (hP a).2 b hb
    have hc : 0 ≤ inverse_twelve_k_sq k / k + 3 / size_parameter_class.sz k := by unfold inverse_twelve_k_sq; positivity
    have h3 : (inverse_twelve_k_sq k / k + 3 / size_parameter_class.sz k) * degree_2 p 1 b ≤ (inverse_twelve_k_sq k / k + 3 / size_parameter_class.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have inv_k_sq_cancel : inverse_twelve_k_sq k / k * k = inverse_twelve_k_sq k := by field_simp
    have h_tower_rewrite : 3 / (size_parameter_class.sz k : ℝ) * k = 3 * k / size_parameter_class.sz k := by ring
    have h4 : (inverse_twelve_k_sq k / k + 3 / size_parameter_class.sz k) * k = inverse_twelve_k_sq k + 3 * k / size_parameter_class.sz k := by rw [add_mul, inv_k_sq_cancel, h_tower_rewrite]
    have h5 := h_aeval_ne_zero_2 i
    have key : degree_2 p (fun l => τ l + (inverse_twelve_k_sq k / k + 3 / size_parameter_class.sz k)) b ≤ normalized_coordinate_transcendence_size_parameter x i := by
      rw [add_constant_transcendence_size_parameter]
      linarith
    refine (weighted_sum_monotone_in_weights (fun l => ?_) b).trans key
    show (indicator_weight_function_transcendence_size_parameter κ x i (.inl l) : ℝ) ≤ _
    rw [inl_eq]
    linarith [(hfτ l).2]
  have H_product_rule := norm_ball_product m (fun a => pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := weight_submodule_polynomial_decomposition.norm_monotonicity (le_transcendence_size_parameter_2 (κ := κ) x i) le_rfl hR
  have hmul := mul_mem_valuation_set_graded_ideal_witt_constructions_2 H_product_rule hR'
  have hθ := positive_transcendence_size_parameter s hk
  have h_pos_n : 0 < N := lt_of_lt_of_le (sz_positive_transcendence_size_parameter_2 k) hN
  have filter_eval_clear_denominator := mul_le_mul_of_nonneg_right hm h_size_param_nonneg
  have theta_s_le_theta := mul_pos hθ h_pos_n
  refine mem_open_sublevel_iff.2 fun a ha => ?_
  have hd := mem_closed_sublevel_iff.1 hmul a ha
  unfold affine_bound_expr
  nlinarith

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter

variable [size_parameter_class]

theorem sz_lower_bound_cubic_transcendence_size_parameter_3 (k : ℕ) : 100 * k ^ 3 ≤ size_parameter_class.sz k := by have := size_parameter_class.lam_ge_100 k; omega

theorem positivity_and_ratio_bounds (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < geometric_decay_term_power_sum_bounds k s j ∧ 0 ≤ geometric_decay_term_power_sum_bounds k s (j - 1) ∧ geometric_decay_term_power_sum_bounds k s (j - 1) ≤ geometric_decay_term_power_sum_bounds k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ base_scale_factor k s ∧ base_scale_factor k s ≤ geometric_decay_term_power_sum_bounds k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * k_sq_plus_k_hilbert_nullstellensatz_core k) := by
    unfold k_sq_plus_k_hilbert_nullstellensatz_core; apply one_div_pos.mpr; nlinarith
  have hr : inverse_twelve_k_sq k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold inverse_twelve_k_sq; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : geometric_decay_term_power_sum_bounds k s j = 1 / (4 * k_sq_plus_k_hilbert_nullstellensatz_core k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold geometric_decay_term_power_sum_bounds; rw [if_neg (by omega), hr]
  have hc1 : geometric_decay_term_power_sum_bounds k s 1 = 1 / (4 * k_sq_plus_k_hilbert_nullstellensatz_core k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold geometric_decay_term_power_sum_bounds; rw [if_neg (by omega), hr]
  have hcpos : 0 < geometric_decay_term_power_sum_bounds k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have h_decay_positive : 0 < geometric_decay_term_power_sum_bounds k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have decay_bounds : 0 ≤ geometric_decay_term_power_sum_bounds k s (j - 1) ∧ geometric_decay_term_power_sum_bounds k s (j - 1) ≤ geometric_decay_term_power_sum_bounds k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : geometric_decay_term_power_sum_bounds k s (j - 1) = 1 / (4 * k_sq_plus_k_hilbert_nullstellensatz_core k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold geometric_decay_term_power_sum_bounds; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : geometric_decay_term_power_sum_bounds k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold geometric_decay_term_power_sum_bounds; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have h_log_height_bound_2 : base_scale_factor k s = geometric_decay_term_power_sum_bounds k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold base_scale_factor; rw [← hr]; ring
  have h_decay_le : geometric_decay_term_power_sum_bounds k s 1 ≤ geometric_decay_term_power_sum_bounds k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, decay_bounds.1, decay_bounds.2, ?_, ?_⟩
  · rw [h_log_height_bound_2]; exact div_nonneg (mul_nonneg h_decay_positive.le hr0.le) (by norm_num)
  · rw [h_log_height_bound_2]
    have := mul_le_mul_of_nonneg_right h_decay_le hr0.le
    linarith

theorem algebraic_inequality_chain_transcendence_size_parameter (K R w c e c1 sc_nnreal mu ga a_i_in_sphere_radius_one S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (c1_nonneg : 0 ≤ c1) (hc1 : c1 ≤ w)
    (h_coefficient_nonneg : 0 ≤ sc_nnreal) (h_log_height_bound_2 : sc_nnreal ≤ w / 20) (h_mu_bound_2 : mu ≤ (1 + 2 * K) * sc_nnreal) (h_ga_nonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (h_bound_in_sphere : a_i_in_sphere_radius_one ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * sc_nnreal) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * sc_nnreal ≤ S) :
    c * a_i_in_sphere_radius_one + mu + sc_nnreal + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have h_one_le_pow : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have r_nonneg : 0 < R := by linarith
  have cons_le_sum_pairs : 0 ≤ 1 / R := one_div_nonneg.mpr r_nonneg.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR cons_le_sum_pairs
    have mul_inv_cancel_2 : R * (1 / R) = 1 := mul_one_div_cancel r_nonneg.ne'
    linarith
  have h_kw_nonneg : 0 ≤ K * w := mul_nonneg hK0.le hw
  have cubic_power_nonneg : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have weighted_summable_submodule := mul_le_mul_of_nonneg_left hF h_kw_nonneg
  have zmod_two := mul_le_mul_of_nonneg_left hF cubic_power_nonneg
  have positivity_and_upper_bound : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have valuation_subring_matrix_transfer : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right c1_nonneg hu1
  have lie_adjoint_and_bilinear_forms : sc_nnreal * (1 / K) ≤ sc_nnreal := mul_le_of_le_one_right h_coefficient_nonneg hu1
  have gaussian_sum_period_domain : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg c1_nonneg (mul_nonneg (by positivity) cons_le_sum_pairs)
  have local_invariant_smooth : 0 ≤ sc_nnreal * (K ^ 2 * (1 / R)) := mul_nonneg h_coefficient_nonneg (mul_nonneg (by positivity) cons_le_sum_pairs)
  have almost_finite_zeros : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga h_ga_nonneg hw
  have intermediate_field_discriminant_bounds : sc_nnreal * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul h_log_height_bound_2 hga h_ga_nonneg (by linarith)
  have ts_bounded_diophantine : K * sc_nnreal ≤ K * (w / 20) := mul_le_mul_of_nonneg_left h_log_height_bound_2 hK0.le
  have discriminant_log_bound_with_theta : sc_nnreal ≤ K * sc_nnreal := le_mul_of_one_le_left h_coefficient_nonneg hK
  have germ_transcendence_degree : 12 * K ^ 4 * w * a_i_in_sphere_radius_one ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left h_bound_in_sphere (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have gram_determinant_properties : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right gram_determinant_properties hw
  have nilpotent_matrix_norm_bounds : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans gram_determinant_properties) hw
  have valuation_integral_closure_convergence : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw h_one_le_pow
  linarith

theorem sum_bound_by_c_K_sq {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have log_height_bound : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have h_min_spec : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb h_min_spec
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have h_mul_nonneg := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => log_height_bound f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

theorem weighted_sum_lower_bound_transcendence_size_parameter {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (r_nonneg : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have k_div_r_nonneg : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr r_nonneg.le)
  have h_val_nonneg : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have log_height_bound : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact k_div_r_nonneg
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum log_height_bound
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => k_div_r_nonneg)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard k_div_r_nonneg
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have opaque_X_property_from_group_data : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have ideal_restriction_norm_bound : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A,
      d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have exp_nilpotent_intertiner : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left opaque_X_property_from_group_data ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left h_val_nonneg (by linarith)
  linarith

theorem existence_of_valid_assignment_top_level : existence_of_valid_assignment := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ p_adic_solution_uniqueness_implies_norm_bound hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have h_one_le_pow : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (size_parameter_class.sz k : ℝ) := by exact_mod_cast sz_lower_bound_cubic_transcendence_size_parameter_3 k
  have r_nonneg : (0 : ℝ) < size_parameter_class.sz k := by linarith
  have card_le_k : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : inverse_twelve_k_sq k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ inverse_twelve_k_sq k := by rw [heC]; positivity
  have h_inv_twelve_bound : inverse_twelve_k_sq k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have h_div_le : inverse_twelve_k_sq k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) h_inv_twelve_bound
  have h_div_nonneg : 0 ≤ inverse_twelve_k_sq k / k := div_nonneg he0 hK0.le
  have h_sum_bound_19 : ∀ j, j < s → ∑ f, (g j f : ℝ) * p_adic_solution_uniqueness_implies_norm_bound j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * p_adic_solution_uniqueness_implies_norm_bound j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right card_le_k (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have eval_denom_bound : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := h_sum_bound_19 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have helper_prop_in_P : ∀ l, ⌈(τ l + inverse_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ)⌉₊ < size_parameter_class.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + inverse_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) r_nonneg.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + inverse_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (size_parameter_class.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) r_nonneg.le
    have h3 : (⌈(τ l + inverse_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ)⌉₊ : ℝ) < size_parameter_class.sz k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * inverse_twelve_k_sq k) * (size_parameter_class.sz k : ℝ)⌉₊ ≤ k * k * size_parameter_class.sz k := by
    intro i
    have h_lt_self := eval_denom_bound i i.isLt
    have h_diag_bound := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * inverse_twelve_k_sq k) * (size_parameter_class.sz k : ℝ) := mul_nonneg (by linarith) r_nonneg.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * inverse_twelve_k_sq k) * (size_parameter_class.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (size_parameter_class.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) r_nonneg.le
    have h4 : (size_parameter_class.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (size_parameter_class.sz k : ℝ) := le_mul_of_one_le_left r_nonneg.le hK2
    have h3 : (⌈(γ i + 2 * inverse_twelve_k_sq k) * (size_parameter_class.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * size_parameter_class.sz k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + inverse_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ)⌉₊, helper_prop_in_P l⟩,
      fun i => ⟨⌈(γ i + 2 * inverse_twelve_k_sq k) * (size_parameter_class.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (size_parameter_class.sz k : ℝ) ≤ p_adic_solution_uniqueness_implies_norm_bound i f)), ?_, ?_, ?_⟩

  · unfold valid_assignment_conditions
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + inverse_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ) :=
          mul_nonneg (by linarith [(hτ l).1]) r_nonneg.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + inverse_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ))
      have h3 : (τ l + inverse_twelve_k_sq k / k + 3 / (size_parameter_class.sz k : ℝ)) * (size_parameter_class.sz k : ℝ) =
          (τ l + inverse_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) r_nonneg.ne']
      unfold normalized_index_value
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ r_nonneg]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ r_nonneg, h3]
        apply max_le <;> linarith
    · intro i
      unfold normalized_coordinate_transcendence_size_parameter
      dsimp only
      rw [le_div_iff₀ r_nonneg]
      exact Nat.le_ceil _
  · unfold exp_dominance_condition
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold affine_bound_expr nonneg_gap gap_expression normalized_coordinate_transcendence_size_parameter
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, h_ratio_bound_4, h_ratio_bound, h_siegel_exists, ratio_bound_2⟩ := positivity_and_ratio_bounds k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ geometric_decay_term_power_sum_bounds k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : geometric_decay_term_power_sum_bounds k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ geometric_decay_term_power_sum_bounds k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have h_mu_bound_2 : linear_weighted_base k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * base_scale_factor k s := by
        unfold linear_weighted_base
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) h_siegel_exists
      have h_bound_in_sphere : (⌈(γ ↑i + 2 * inverse_twelve_k_sq k) * (size_parameter_class.sz k : ℝ)⌉₊ : ℝ) / (size_parameter_class.sz k : ℝ) ≤
          γ ↑i + 2 * inverse_twelve_k_sq k + 1 / (size_parameter_class.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * inverse_twelve_k_sq k + 1 / (size_parameter_class.sz k : ℝ)) * (size_parameter_class.sz k : ℝ) =
            (γ ↑i + 2 * inverse_twelve_k_sq k) * (size_parameter_class.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel r_nonneg.ne'
        rw [div_le_iff₀ r_nonneg, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) r_nonneg.le)).le
      refine algebraic_inequality_chain_transcendence_size_parameter (k : ℝ) (size_parameter_class.sz k : ℝ) (geometric_decay_term_power_sum_bounds k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (geometric_decay_term_power_sum_bounds k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-geometric_decay_term_power_sum_bounds k s (↑i + 1)) * h12) heC h_ratio_bound_4 h_ratio_bound h_siegel_exists ratio_bound_2 h_mu_bound_2 hi.2.1
        (eval_denom_bound i i.isLt) h_bound_in_sphere ?_
      refine weighted_sum_lower_bound_transcendence_size_parameter _ (k : ℝ) (size_parameter_class.sz k : ℝ) _ (base_scale_factor k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => p_adic_solution_uniqueness_implies_norm_bound ↑i f) hK0.le r_nonneg (by linarith) h_siegel_exists card_le_k (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold nonneg_gap gap_expression
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, h_ratio_bound_4, -, h_siegel_exists, -⟩ := positivity_and_ratio_bounds k s (↑i + 1) hk (by omega) (by omega)
      have hb : geometric_decay_term_power_sum_bounds k s (↑i + 1) - 2 * geometric_decay_term_power_sum_bounds k s (↑i + 1 - 1) - 4 * base_scale_factor k s ≤ geometric_decay_term_power_sum_bounds k s (↑i + 1) := by
        linarith
      exact sum_bound_by_c_K_sq _ (k : ℝ) (geometric_decay_term_power_sum_bounds k s (↑i + 1)) _ (base_scale_factor k s) (fun f => g ↑i f)
        (fun f => p_adic_solution_uniqueness_implies_norm_bound ↑i f) hK0.le hcpos.le hb h_siegel_exists card_le_k
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter

end

end
