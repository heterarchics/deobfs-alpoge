import Proofs.hilbert_nullstellensatz_core
import Proofs.weighted_degree_components
import Proofs.weight_submodule_inclusions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section arith

theorem sz_at_least_two (k : ℕ) : 2 ≤ tower_height k := by
  unfold tower_height
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem cubic_lower_bound_hilbert_nullstellensatz_core (k : ℕ) : 36 * k ^ 3 ≤ tower_height k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left h1.le 3
  have pow_k_eq_16 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have h4 : 6 + 3 * k ≤ 2 ^ (k + 4) := by omega
  have h5 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := Nat.lt_two_pow_self.le
  unfold tower_height
  calc 36 * k ^ 3 ≤ 2 ^ 6 * (2 ^ k) ^ 3 := Nat.mul_le_mul (by norm_num) h3
    _ = 2 ^ (6 + 3 * k) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (h4.trans h5)

private theorem positivity_hilbert_nullstellensatz_core (k : ℕ) : (0 : ℝ) < tower_height k := by
  have := sz_at_least_two k
  exact_mod_cast (show 0 < tower_height k by omega)

theorem ratio_three_k_over_sz_le_w {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / tower_height k ≤ inverse_twelve_k_sq k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ tower_height k := by exact_mod_cast cubic_lower_bound_hilbert_nullstellensatz_core k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h_r_nonneg := positivity_hilbert_nullstellensatz_core k
  have transfer_prop_a : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [inverse_twelve_k_sq, div_le_div_iff₀ h_r_nonneg transfer_prop_a]
  nlinarith

theorem positive_transcendence_size_parameter {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < base_scale_factor k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < evaluate_symmetric_form k := by unfold evaluate_symmetric_form; positivity
  have he : 0 < inverse_twelve_k_sq k := by unfold inverse_twelve_k_sq; positivity
  have hc : 0 < C_map_subtype_commutes k s 1 := by
    unfold C_map_subtype_commutes
    rw [if_neg one_ne_zero]
    positivity
  unfold base_scale_factor
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem component_le_one (x : index_data_structure ι φ s k) (l : ι) : (normalized_index_value x l : ℝ) ≤ 1 := by
  have h2 := sz_at_least_two k
  have hx : (x.1 l : ℕ) < tower_height k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ tower_height k := max_le h2 hx.le
  simp only [normalized_index_value, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (positivity_hilbert_nullstellensatz_core k)]
  exact_mod_cast hle

private theorem le_one_transcendence_size_parameter (x : index_data_structure ι φ s k) (l : structure_equiv_lift ι κ φ s) : (node_scale_map x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact component_le_one x l
  · simp [node_scale_map]
  · simp [node_scale_map]
  · exact component_le_one x l
  · simp [node_scale_map]

theorem inl_eq (x : index_data_structure ι φ s k) (i : Fin s) (l : ι) : (indicator_weight_hilbert_nullstellensatz_core κ x i (.inl l) : ℝ) = normalized_index_value x l := by
  have hT : (Sum.inl l : structure_equiv_lift ι κ φ s) ∈ prefix_filter_set κ i := by simp [prefix_filter_set]
  simp only [indicator_weight_hilbert_nullstellensatz_core, hT, ↓reduceIte]
  rfl

theorem le_transcendence_size_parameter_2 (x : index_data_structure ι φ s k) (i : Fin s) (l : structure_equiv_lift ι κ φ s) :
    (indicator_weight_hilbert_nullstellensatz_core κ x i l : ℝ) ≤ coefficients_small_mod_p (prefix_filter_set κ i) l := by
  by_cases h : l ∈ prefix_filter_set κ i
  · simp only [indicator_weight_hilbert_nullstellensatz_core, coefficients_small_mod_p, h, ↓reduceIte]
    exact le_one_transcendence_size_parameter x l
  · simp [indicator_weight_hilbert_nullstellensatz_core, coefficients_small_mod_p, h]

theorem add_constant_transcendence_size_parameter {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : spanning_communicator_condition dep) :
    degree_2 p (fun l => τ l + c) b = degree_2 p τ b + c * degree_2 p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb =>
    rw [total_degree_add, total_degree_add, total_degree_add, ha, hb]; ring
  | single v e =>
    simp only [degree_2, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem injective_transcendence_size_parameter : Function.Injective (embed_bounded_vector (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) => u.1) h
  simp only [embed_bounded_vector, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem mapDomain_2 (ω : structure_equiv_lift ι κ φ s → ℝ) (b : spanning_communicator_condition (fun _ : ι => n)) :
    degree_2 p ω (Finsupp.mapDomain (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n) b) = degree_2 p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb => rw [Finsupp.mapDomain_add, total_degree_add, total_degree_add, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [degree_2, Finsupp.weight_single]
    rfl

theorem membership_transfer_transcendence_size_parameter {ω : structure_equiv_lift ι κ φ s → ℝ} {γ : ℝ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n)}
    (h : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.positive_valuation_set p) (fun l => ω (.inl l)) γ) :
    pair_shift (κ := κ) (φ := φ) (s := s) p n P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) ω γ := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  change a ∈ (rename (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injective_transcendence_size_parameter] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [mapDomain_2]
  exact mem_closed_sublevel_iff.1 h b hb

theorem finset_prod_valuation {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep), (∀ a, Q a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) → ∏ a, Q a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using mem_set_mul_pow_grade (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mem_set_mul_add_grade (h 0) (finset_prod_valuation m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem product_in_ideal_class_holds : product_in_ideal_class_ideal_membership_bounds := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N h_good_regime hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, h_aeval_ne_zero_4⟩ := h_good_regime
  have h_size_param_nonneg : 0 ≤ normalized_coordinate_transcendence_size_parameter x i := by unfold normalized_coordinate_transcendence_size_parameter; positivity
  have h_ratio_bound_4 := ratio_three_k_over_sz_le_w hk
  have he : 0 ≤ inverse_twelve_k_sq k := by unfold inverse_twelve_k_sq; positivity
  have hfac : ∀ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (fun l => (indicator_weight_hilbert_nullstellensatz_core κ x i l : ℝ)) (normalized_coordinate_transcendence_size_parameter x i) := by
    intro a
    apply membership_transfer_transcendence_size_parameter
    refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h1 : degree_2 p 1 b ≤ k := mem_closed_sublevel_iff.1 (hP a).1 b hb
    have h2 : degree_2 p τ b ≤ γ i := mem_closed_sublevel_iff.1 (hP a).2 b hb
    have hc : 0 ≤ inverse_twelve_k_sq k / k + 3 / tower_height k := by unfold inverse_twelve_k_sq; positivity
    have h3 : (inverse_twelve_k_sq k / k + 3 / tower_height k) * degree_2 p 1 b ≤ (inverse_twelve_k_sq k / k + 3 / tower_height k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have inv_k_sq_cancel : inverse_twelve_k_sq k / k * k = inverse_twelve_k_sq k := by field_simp
    have h_tower_rewrite : 3 / (tower_height k : ℝ) * k = 3 * k / tower_height k := by ring
    have h4 : (inverse_twelve_k_sq k / k + 3 / tower_height k) * k = inverse_twelve_k_sq k + 3 * k / tower_height k := by rw [add_mul, inv_k_sq_cancel, h_tower_rewrite]
    have h5 := h_aeval_ne_zero_4 i
    have key : degree_2 p (fun l => τ l + (inverse_twelve_k_sq k / k + 3 / tower_height k)) b ≤ normalized_coordinate_transcendence_size_parameter x i := by
      rw [add_constant_transcendence_size_parameter]
      linarith
    refine (valuation_ring_monotone_in_bound (fun l => ?_) b).trans key
    show (indicator_weight_hilbert_nullstellensatz_core κ x i (.inl l) : ℝ) ≤ _
    rw [inl_eq]
    linarith [(hfτ l).2]
  have H_product_rule := finset_prod_valuation m (fun a => pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := weight_submodule_polynomial_decomposition.norm_set_monotone_membership (le_transcendence_size_parameter_2 (κ := κ) x i) le_rfl hR
  have hmul := mem_set_mul_add_grade H_product_rule hR'
  have hθ := positive_transcendence_size_parameter s hk
  have h_pos_n : 0 < N := lt_of_lt_of_le (positivity_hilbert_nullstellensatz_core k) hN
  have filter_eval_clear_denominator := mul_le_mul_of_nonneg_right hm h_size_param_nonneg
  have theta_s_le_theta := mul_pos hθ h_pos_n
  refine mem_open_sublevel_iff.2 fun a ha => ?_
  have hd := mem_closed_sublevel_iff.1 hmul a ha
  unfold affine_bound_expr
  nlinarith

end bounded_height_framework.hilbert_nullstellensatz_core
