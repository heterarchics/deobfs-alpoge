module

public import Proofs.lipschitz_fiber_bounds

public import Proofs.lipschitz_hom_continuity

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

private theorem zero_is_valid_exponent : measurable_bdd_above_on_Ico p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact le_rfl⟩⟩

private theorem weight_smul_preserved {γ : ℝ → NNReal} (c : NNReal) (hγ : measurable_bdd_above_on_Ico p γ) :
    measurable_bdd_above_on_Ico p (c • γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  exact ⟨hγ.1.const_smul c, ⟨c * C, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact mul_le_mul' le_rfl (hC ⟨μ, hμ, rfl⟩)⟩⟩

private theorem weight_add_preserved {γ γ' : ℝ → NNReal} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') :
    measurable_bdd_above_on_Ico p (γ + γ') := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact ⟨hγ.1.add hγ'.1, ⟨C + C', by
    rintro _ ⟨μ, hμ, rfl⟩
    exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)⟩⟩

private theorem one_point_neq_self (t : OnePoint (ZMod p)) : one_point_swap_infinity_and_zero t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem one_point_embedding_nonzero (s : OnePoint (ZMod p)) : one_point_to_finsupp s ≠ 0 := by
  simpa using (dual_basis_linear_independent_lipschitz_homomorphism_fiber_function (one_point_neq_self s).symm).ne_zero 0

private theorem linear_map_additive (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' : ℝ → NNReal} (hγ : measurable_bdd_above_on_Ico p γ)
    (hγ' : measurable_bdd_above_on_Ico p γ') (t : OnePoint (ZMod p)) :
    linear_combination_of_evaluations B (γ + γ') t = entropy_decomposition_determinant.normed_smul_metric_space.box (linear_combination_of_evaluations B γ t) (linear_combination_of_evaluations B γ' t) :=
  admissible_data_probabilistic_independence_bounds.f_map_add B hγ hγ' (one_point_embedding_nonzero t)

private theorem eval_smul_scalar (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → NNReal} (hγ : measurable_bdd_above_on_Ico p γ) (c : NNReal)
    (t : OnePoint (ZMod p)) : linear_combination_of_evaluations B (c • γ) t = c • linear_combination_of_evaluations B γ t :=
  admissible_data_probabilistic_independence_bounds.f_map_smul B hγ c (one_point_embedding_nonzero t)

private theorem sum_map_lipschitz (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : dist (fibonacci_map_zmod_p p N z s) (fibonacci_map_zmod_p p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have h := sum_dist_le_sum_dist p (Finset.map (proportional_entries_from p) N) (fun v => z (Function.invFun (proportional_entries_from p) v))
    (fun v => z' (Function.invFun (proportional_entries_from p) v)) (proportional_entries_from p s)
  simp only [Finset.sum_map, Function.leftInverse_invFun (proportional_entries_from p).injective _] at h
  exact h

private theorem approx_preserves_aggregation (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hz : ∀ v ∈ N, entropy_decomposition_determinant.normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v)) : entropy_decomposition_determinant.normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (fibonacci_map_zmod_p p N z s) := by
  refine (hn.witness_equivalence_under_condition).mp (closeness_preserved_under_frobenius_sum p _ _ _ hn fun v boolean_component_weight => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp boolean_component_weight
  rw [Function.leftInverse_invFun (proportional_entries_from p).injective u]
  exact (hn.witness_equivalence_under_condition).mpr (hz u hu)

private theorem box_scalar_aggregation_identity (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hz : ∀ v ∈ N, entropy_decomposition_determinant.normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v)) (c : NNReal) :
    fibonacci_map_zmod_p p N (fun v => entropy_decomposition_determinant.normed_smul_metric_space.box (z v) (c • n)) s =
      entropy_decomposition_determinant.normed_smul_metric_space.box (fibonacci_map_zmod_p p N z s) (((N.card : NNReal) * c) • n) := by
  have h := sum_add_smul_eq p (Finset.map (proportional_entries_from p) N) (fun v => z (Function.invFun (proportional_entries_from p) v))
    (proportional_entries_from p s) hn (fun v boolean_component_weight => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp boolean_component_weight
      rw [Function.leftInverse_invFun (proportional_entries_from p).injective u]
      exact (hn.witness_equivalence_under_condition).mpr (hz u hu)) (fun _ => c)
  simpa [fibonacci_map_zmod_p, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using h

private theorem inverse_function_weight_transfer {B : admissible_data_probabilistic_independence_bounds p M} {γ : ℝ → NNReal}
    (hγ : measurable_bdd_above_on_Ico p γ) {y : M.F} (hy : lipschitz_homomorphism_fiber_function.transcendence_setup_transcendence_approximation_main B γ y) :
    triple_collinearity (fun v => lipschitz_homomorphism_fiber_function.half_sum_def B γ (Function.invFun (proportional_entries_from p) v)) y := by
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) (proportional_entries_from p u) = u :=
    Function.leftInverse_invFun (proportional_entries_from p).injective
  have h0 : Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) =
      ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((0 : ZMod p) : OnePoint (ZMod p))]; congr 1
    exact congrArg Option.some (map_zero (algebraMap (ZMod p) (positive_valuation_set p))).symm
  have h1 : Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) =
      ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((1 : ZMod p) : OnePoint (ZMod p))]; congr 1
  have hi : Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) (OnePoint.infty : OnePoint (positive_valuation_set p)) =
      OnePoint.infty := by
    rw [← hinv OnePoint.infty]; congr 1
  have height_zero_one_bound_2 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    simp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1, hi]
  · exact transcendence_setup_transcendence_approximation_main.equivalent_pair_orthogonality_transfer hγ hy height_zero_one_bound_2
  · exact transcendence_setup_transcendence_approximation_main.equivalent_pair_orthogonality_transfer hγ hy (OnePoint.coe_ne_infty _)
  · exact transcendence_setup_transcendence_approximation_main.equivalent_pair_orthogonality_transfer hγ hy (OnePoint.coe_ne_infty _)

private theorem indicator_weight_aggregation_formula {B : admissible_data_probabilistic_independence_bounds p M} {γ : ℝ → NNReal} (hγ : measurable_bdd_above_on_Ico p γ)
    {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : NNReal) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, lipschitz_homomorphism_fiber_function.transcendence_setup_transcendence_approximation_main B γ (y v))
    (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => entropy_decomposition_determinant.normed_smul_metric_space.box (ω • lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v) (y v)) s =
      entropy_decomposition_determinant.normed_smul_metric_space.box
        (entropy_decomposition_determinant.normed_smul_metric_space.box ((((N.card : NNReal) * ω - limit_delta_constant_weight N ω) / 2) • lipschitz_homomorphism_fiber_function.V B γ)
          (limit_delta_constant_weight N ω • lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ (jac_times_prod N ω s)))
        (fibonacci_map_zmod_p p N y s) := by
  have adelic_point_in_open : entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (lipschitz_homomorphism_fiber_function.V B γ) (lipschitz_homomorphism_fiber_function.V' B γ) :=
    V_V_prime_orthogonal B hγ
  have h_witness_6 : ∀ v, entropy_decomposition_determinant.normed_smul_metric_space.valid_params_probabilistic_independence_bounds (lipschitz_homomorphism_fiber_function.V B γ) (lipschitz_homomorphism_fiber_function.V' B γ)
      (lipschitz_homomorphism_fiber_function.half_sum_def B γ v) := fun v => (nonneg_pairing_implies_VV B hγ hγ v).1
  have embed_extended_into_augmented : ∀ v ∈ N, entropy_decomposition_determinant.normed_smul_metric_space.valid_params_probabilistic_independence_bounds (lipschitz_homomorphism_fiber_function.V B γ) (lipschitz_homomorphism_fiber_function.V' B γ) (y v) :=
    fun v boolean_component_weight => transcendence_setup_transcendence_approximation_main.nonneg_pairing_implies_VV hγ (hy v boolean_component_weight)
  have h_linear_map : ∀ (c : NNReal) v, c • lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v =
      entropy_decomposition_determinant.normed_smul_metric_space.box (c • lipschitz_homomorphism_fiber_function.half_sum_def B γ v) ((c * (1 / 2)) • lipschitz_homomorphism_fiber_function.V B γ) := by
    intro c v
    rw [← (half_convolution_decomposition B hγ v).1, entropy_decomposition_determinant.normed_smul_metric_space.box_equivariant, smul_smul]
  have hz : ∀ v ∈ N, entropy_decomposition_determinant.normed_smul_metric_space.valid_params_probabilistic_independence_bounds (lipschitz_homomorphism_fiber_function.V B γ) (lipschitz_homomorphism_fiber_function.V' B γ)
      (entropy_decomposition_determinant.normed_smul_metric_space.box (ω • lipschitz_homomorphism_fiber_function.half_sum_def B γ v) (y v)) :=
    fun v boolean_component_weight => entropy_decomposition_determinant.normed_smul_metric_space.valid_params_probabilistic_independence_bounds.box adelic_point_in_open ((h_witness_6 v).smul ω) (embed_extended_into_augmented v boolean_component_weight)
  have almost_every : ∀ v ∈ N, entropy_decomposition_determinant.normed_smul_metric_space.box (ω • lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v) (y v) =
      entropy_decomposition_determinant.normed_smul_metric_space.box (entropy_decomposition_determinant.normed_smul_metric_space.box (ω • lipschitz_homomorphism_fiber_function.half_sum_def B γ v) (y v))
        ((ω * (1 / 2)) • lipschitz_homomorphism_fiber_function.V B γ) := fun v boolean_component_weight => by
    rw [h_linear_map]
    exact step_commute_scalar adelic_point_in_open ((h_witness_6 v).smul ω) (embed_extended_into_augmented v boolean_component_weight) _
  rw [sum_map_congruence N s almost_every, box_scalar_aggregation_identity N s adelic_point_in_open hz]
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) (proportional_entries_from p u) = u :=
    Function.leftInverse_invFun (proportional_entries_from p).injective
  have distance_triangle_ineq := weighted_sum_decomposition_probabilistic_independence_bounds_3 p (sub_unit_trivial B)
    (indicator_invfun_summable hγ hI) N
    (fun v => y (Function.invFun (proportional_entries_from p) v))
    (fun v boolean_component_weight => by simpa only [hinv] using inverse_function_weight_transfer hγ (hy v boolean_component_weight))
    (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
  simp only [hinv] at distance_triangle_ineq
  change fibonacci_map_zmod_p p N (fun v => entropy_decomposition_determinant.normed_smul_metric_space.box (ω • lipschitz_homomorphism_fiber_function.half_sum_def B γ v) (y v)) s =
    entropy_decomposition_determinant.normed_smul_metric_space.box (limit_delta_constant_weight N ω • lipschitz_homomorphism_fiber_function.half_sum_def B γ (jac_times_prod N ω s)) (fibonacci_map_zmod_p p N y s) at distance_triangle_ineq
  have hA := (h_witness_6 (jac_times_prod N ω s)).smul (limit_delta_constant_weight N ω)
  have hY := approx_preserves_aggregation N s adelic_point_in_open embed_extended_into_augmented
  rw [distance_triangle_ineq, h_linear_map, entropy_decomposition_determinant.normed_smul_metric_space.op_commutativity (_ • lipschitz_homomorphism_fiber_function.V B γ),
    (entropy_decomposition_determinant.normed_smul_metric_space.valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility adelic_point_in_open hA _ _).1,
    ← step_commute_scalar adelic_point_in_open hA hY]
  have hle : limit_delta_constant_weight N ω ≤ (N.card : NNReal) * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using density_upper_bound_probabilistic_independence_bounds N fun _ => ω
  congr 3
  rw [← NNReal.coe_inj]
  push_cast [NNReal.coe_sub hle]
  ring

private theorem V_at_zero_is_zero_cone_energy_and_norm_expansion (B : admissible_data_probabilistic_independence_bounds p M) : lipschitz_homomorphism_fiber_function.V B 0 = 0 := by
  have h := V_smul_scalar B (zero_is_valid_exponent (p := p)) 0
  rwa [zero_smul, entropy_decomposition_determinant.normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at h

private theorem eval_membership_in_range (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → NNReal} (hγ : measurable_bdd_above_on_Ico p γ)
    (v : OnePoint (ZMod p)) :
    lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v ∈ entropy_decomposition_determinant.normed_smul_metric_space.special_inverse_set (approx_set_construction B fun _ => v) := by
  classical
  have h_good_regime : parameter_constraints_modular_lift_approximations (fun _ : ℝ => v) 0 (fun t => if t = v then γ else 0) := by
    refine ⟨zero_is_valid_exponent, fun t => ?_, fun t μ hμ => ?_⟩
    · split_ifs
      exacts [hγ, zero_is_valid_exponent]
    · split_ifs at hμ with h
      · exact h.symm
      · exact absurd rfl hμ
  have h := parameter_constraints_modular_lift_approximations.lift_zero_mem B h_good_regime
  rw [parameter_constraints_modular_lift_approximations.field_decomposition_single_site B h_good_regime (s := v)
    fun u hu μ _ => by simp [hu]] at h
  simpa [V_at_zero_is_zero_cone_energy_and_norm_expansion, entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left] using h

private theorem measurable_level_set_is_weight {q : ℕ} {κ : ℝ → ℕ} (hκ : Measurable κ) (n : ℕ) :
    measurable_bdd_above_on_Ico q ((κ ⁻¹' {n}).indicator Real.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator (hκ (measurableSet_singleton n)), ⟨(q : NNReal), ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ κ ⁻¹' {n}
  · simpa [h, Real.toNNReal_le_iff_le_coe] using hμ.2.le
  · simp [h]

private noncomputable def compose_structure_with_map (B : admissible_data_probabilistic_independence_bounds p M) (g : eventually_basis_fixing_subgroup p) : admissible_data_probabilistic_independence_bounds p M :=
  { B with
    φ := B.φ.comp (B.a.hom g)
    theta_log_map := fun ι _ S => (B.theta_log_map ι _).trans (B.a.theta_log_map g ι S) }

private theorem transformed_F_eval_on_linear_equiv (B : admissible_data_probabilistic_independence_bounds p M) (g : eventually_basis_fixing_subgroup p) (γ : ℝ → NNReal) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    (compose_structure_with_map B g).F γ d = B.F γ ((g : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p) d) := by
  unfold admissible_data_probabilistic_independence_bounds.F
  split_ifs with h
  · exact congrArg (entropy_decomposition_determinant.finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.theta_log_map Unit)) ((B.B.is_orthogonal_to_span_generalized ⟨γ, h⟩).module_map_equiv g d hd)
  · rfl

private theorem transformed_H_eval_on_linear_equiv (B : admissible_data_probabilistic_independence_bounds p M) (g : eventually_basis_fixing_subgroup p) (γ : ℝ → NNReal) {φ : complex_structure_matrix p}
    (hφ : is_nonzero_vanishing_eventually p φ) :
    (compose_structure_with_map B g).H γ φ =
      B.H γ (φ ∘ₗ ((g : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p).symm : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p)) := by
  unfold admissible_data_probabilistic_independence_bounds.H
  split_ifs with h
  · exact congrArg (entropy_decomposition_determinant.finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.theta_log_map Unit)) ((B.B.is_orthogonal_to_span_generalized ⟨γ, h⟩).module_map_eq g φ hφ)
  · rfl

private theorem compose_with_equiv_symm_preserves_property (g : eventually_basis_fixing_subgroup p) {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) :
    is_nonzero_vanishing_eventually p (φ ∘ₗ ((g : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p).symm : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p)) := by
  refine ⟨fun h0 => hφ.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have h1 := LinearMap.congr_fun h0 ((g : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p) v)
    simpa using h1
  · filter_upwards [hφ.2, (g⁻¹).2] with n hn hg
    have hg' : (g : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p).symm (e p n) = e p n := hg
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hg', hn]

private theorem eventually_zero_in (v : finsupp_zmod_p p) : ∀ᶠ n in atTop, v n = 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact v.support.finite_toSet.eventually_cofinite_notMem.mono fun n hn => by simpa using hn

private theorem standard_basis_element (i j : ℕ) : e p i j = if i = j then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private def shear_map_linear_equiv (ψ : complex_structure_matrix p) (w : finsupp_zmod_p p) (hw : ψ w = 0) : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p where
  toFun v := v + ψ v • w
  invFun v := v - ψ v • w
  map_add' u v := by simp only [map_add, add_smul]; abel
  map_smul' c v := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  left_inv v := by simp only [map_add, map_smul, hw, smul_eq_mul, mul_zero, add_zero, add_sub_cancel_right]
  right_inv v := by simp only [map_sub, map_smul, hw, smul_eq_mul, mul_zero, sub_zero, sub_add_cancel]

private def shear_map_as_group_element (ψ : complex_structure_matrix p) (w : finsupp_zmod_p p) (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0) : eventually_basis_fixing_subgroup p :=
  ⟨shear_map_linear_equiv ψ w hw, by
    change ∀ᶠ n in atTop, e p n + ψ (e p n) • w = e p n
    filter_upwards [hψ] with n hn
    rw [hn, zero_smul, add_zero]⟩

private theorem shear_map_element_action {ψ : complex_structure_matrix p} {w : finsupp_zmod_p p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    (v : finsupp_zmod_p p) : (shear_map_as_group_element ψ w hw hψ).1 v = v + ψ v • w := rfl

private theorem shear_map_fixes_coordinate {ψ : complex_structure_matrix p} {w : finsupp_zmod_p p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    {m : ℕ} (hm : w m = 0) : twist_by_subgroup_element (shear_map_as_group_element ψ w hw hψ) (dual_eval_map p m) = dual_eval_map p m := by
  refine LinearMap.ext fun v => ?_
  change (v - ψ v • w) m = v m
  simp [hm]

private theorem exists_shear_map_matching_vector (i : ℕ) {d : finsupp_zmod_p p} {φ : complex_structure_matrix p} (hφ : ∀ᶠ n in atTop, φ (e p n) = 0)
    (hd : φ d = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p i) = d ∧ twist_by_subgroup_element g (dual_eval_map p i) = φ ∧
      (∀ j < i, φ (e p j) = 0 → g.1 (e p j) = e p j) ∧
      (∀ᶠ m in atTop, g.1 (e p m) = e p m) ∧ ∀ᶠ m in atTop, twist_by_subgroup_element g (dual_eval_map p m) = dual_eval_map p m := by
  obtain ⟨k, hik, hdk, h_phi_trans⟩ :=
    ((eventually_gt_atTop i).and ((eventually_zero_in d).and hφ)).exists
  have hik' : i ≠ k := hik.ne
  have h1 : dual_eval_map p i (e p k) = 0 := by simp [basis_eval_at_index_probabilistic_independence_bounds, hik']
  have h_eventually_zero_4 : ∀ᶠ n in atTop, dual_eval_map p i (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [basis_eval_at_index_probabilistic_independence_bounds, hn.ne]
  let t₁ := shear_map_as_group_element (dual_eval_map p i) (e p k) h1 h_eventually_zero_4
  let ψ : complex_structure_matrix p := φ + (1 - φ (e p i)) • dual_eval_map p k
  have hψ : ∀ v, ψ v = φ v + (1 - φ (e p i)) * v k := fun v => rfl
  have h2 : ψ (d - (e p i + e p k)) = 0 := by
    rw [hψ]
    simp only [map_sub, map_add, hd, h_phi_trans, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      hdk, standard_basis_element, hik', ↓reduceIte]
    ring
  have eventually_psi_zero : ∀ᶠ n in atTop, ψ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn main_result_q_submodule_and_formal_series
    simp [hψ, hn, standard_basis_element, main_result_q_submodule_and_formal_series.ne']
  let t₂ := shear_map_as_group_element ψ (d - (e p i + e p k)) h2 eventually_psi_zero
  have h_fixed : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁).1 (e p j) = e p j := by
    intro j hji hjk h_ne_zero_10
    change t₂.1 (t₁.1 (e p j)) = e p j
    rw [shear_map_element_action, shear_map_element_action]
    simp [basis_eval_at_index_probabilistic_independence_bounds, Ne.symm hji, hψ, h_ne_zero_10, standard_basis_element, hjk]
  have hg₁ : (t₂ * t₁).1 (e p i) = d := by
    change t₂.1 (t₁.1 (e p i)) = d
    have hs : dual_eval_map p i (e p i) = 1 := by simp [basis_eval_at_index_probabilistic_independence_bounds]
    have hc : ψ (e p i + e p k) = 1 := by
      rw [hψ]
      simp only [map_add, h_phi_trans, Finsupp.coe_add, Pi.add_apply, standard_basis_element, hik', ↓reduceIte]
      ring
    rw [shear_map_element_action, shear_map_element_action, hs, one_smul, hc, one_smul, add_sub_cancel]
  let χ : complex_structure_matrix p := dual_eval_map p i - φ ∘ₗ (t₂ * t₁).1.toLinearMap
  have h3 : χ (e p i) = 0 := by
    change dual_eval_map p i (e p i) - φ ((t₂ * t₁).1 (e p i)) = 0
    rw [hg₁, hd]
    simp [basis_eval_at_index_probabilistic_independence_bounds]
  have h_eventually_zero : ∀ᶠ n in atTop, χ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn main_result_q_submodule_and_formal_series
    change dual_eval_map p i (e p n) - φ ((t₂ * t₁).1 (e p n)) = 0
    rw [h_fixed n (hik.trans main_result_q_submodule_and_formal_series).ne' main_result_q_submodule_and_formal_series.ne' hn, hn]
    simp [basis_eval_at_index_probabilistic_independence_bounds, (hik.trans main_result_q_submodule_and_formal_series).ne]
  let t₃ := shear_map_as_group_element χ (e p i) h3 h_eventually_zero
  have hfix : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁ * t₃).1 (e p j) = e p j := by
    intro j hji hjk h_ne_zero_10
    change (t₂ * t₁).1 (t₃.1 (e p j)) = e p j
    have : χ (e p j) = 0 := by
      change dual_eval_map p i (e p j) - φ ((t₂ * t₁).1 (e p j)) = 0
      rw [h_fixed j hji hjk h_ne_zero_10, h_ne_zero_10]
      simp [basis_eval_at_index_probabilistic_independence_bounds, Ne.symm hji]
    rw [shear_map_element_action, this, zero_smul, add_zero, h_fixed j hji hjk h_ne_zero_10]
  refine ⟨t₂ * t₁ * t₃, ?_, ?_, ?_, ?_, ?_⟩
  · change (t₂ * t₁).1 (t₃.1 (e p i)) = d
    rw [shear_map_element_action, h3, zero_smul, add_zero, hg₁]
  · refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (t₂ * t₁ * t₃).1.surjective v
    change dual_eval_map p i ((t₂ * t₁ * t₃).1.symm ((t₂ * t₁ * t₃).1 w)) = φ ((t₂ * t₁).1 (t₃.1 w))
    rw [LinearEquiv.symm_apply_apply, shear_map_element_action, map_add, map_smul, hg₁, map_add, map_smul, hd]
    change dual_eval_map p i w = φ ((t₂ * t₁).1 w) + (dual_eval_map p i w - φ ((t₂ * t₁).1 w)) • 1
    rw [smul_eq_mul, mul_one, add_sub_cancel]
  · intro j hj h_ne_zero_10
    exact hfix j hj.ne (hj.trans hik).ne h_ne_zero_10
  · filter_upwards [hφ, eventually_gt_atTop k] with m hm final_assembly_result
    exact hfix m (hik.trans final_assembly_result).ne' final_assembly_result.ne' hm
  · filter_upwards [eventually_zero_in d, eventually_gt_atTop k] with m hdm final_assembly_result
    have hmi : i ≠ m := (hik.trans final_assembly_result).ne
    change twist_by_subgroup_element t₂ (twist_by_subgroup_element t₁ (twist_by_subgroup_element t₃ (dual_eval_map p m))) = dual_eval_map p m
    rw [shear_map_fixes_coordinate _ _ (by simp [standard_basis_element, hmi]), shear_map_fixes_coordinate _ _ (by simp [standard_basis_element, final_assembly_result.ne]),
      shear_map_fixes_coordinate _ _ (by simp [hdm, standard_basis_element, hmi, final_assembly_result.ne])]

private theorem exists_map_two_independent_vectors {d d' : finsupp_zmod_p p} (h_linear_map : LinearIndependent (ZMod p) ![d, d']) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = d ∧ g.1 (e p 1) = d' := by
  rw [LinearIndependent.pair_iff] at h_linear_map
  obtain ⟨l, hl⟩ : ∃ l, d l ≠ 0 := by
    by_contra h
    push Not at h
    have moller_character_formula : d = 0 := Finsupp.ext fun l => by simpa using h l
    exact one_ne_zero (h_linear_map 1 0 (by simp [moller_character_formula])).1
  have hφ : ((d l)⁻¹ • dual_eval_map p l) d = 1 := inv_mul_cancel₀ hl
  have h_witness_75 : ∀ᶠ n in atTop, ((d l)⁻¹ • dual_eval_map p l) (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l] with n hn
    simp [basis_eval_at_index_probabilistic_independence_bounds, hn.ne]
  obtain ⟨g₂, hg₂, -, -, -, -⟩ := exists_shear_map_matching_vector 0 h_witness_75 hφ
  obtain ⟨u, rfl⟩ := g₂.1.surjective d'
  have kernel_nonzero : u - u 0 • e p 0 ≠ 0 := by
    intro h
    have hu : u 0 • e p 0 = u := (sub_eq_zero.1 h).symm
    have := (h_linear_map (u 0) (-1) (by rw [← hg₂, ← map_smul, hu, neg_one_smul, add_neg_cancel])).2
    exact one_ne_zero (neg_eq_zero.1 this)
  obtain ⟨l', hl'⟩ : ∃ l', (u - u 0 • e p 0) l' ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero (Finsupp.ext fun l => by simpa using h l)
  have generator_difference : l' ≠ 0 := by
    rintro rfl
    simp [standard_basis_element] at hl'
  have hχ : (((u - u 0 • e p 0) l')⁻¹ • dual_eval_map p l') (u - u 0 • e p 0) = 1 := inv_mul_cancel₀ hl'
  have h_eventually_diff : ∀ᶠ n in atTop, (((u - u 0 • e p 0) l')⁻¹ • dual_eval_map p l') (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l'] with n hn
    simp [basis_eval_at_index_probabilistic_independence_bounds, hn.ne]
  obtain ⟨h, hh₁, -, hfix, -, -⟩ := exists_shear_map_matching_vector 1 h_eventually_diff hχ
  have hh₀ : h.1 (e p 0) = e p 0 := hfix 0 one_pos (by simp [basis_eval_at_index_probabilistic_independence_bounds, generator_difference])
  have ht : dual_eval_map p 1 (u 0 • e p 0) = 0 := by simp [basis_eval_at_index_probabilistic_independence_bounds]
  have h_eventually_pos : ∀ᶠ n in atTop, dual_eval_map p 1 (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [basis_eval_at_index_probabilistic_independence_bounds, hn.ne]
  refine ⟨g₂ * h * shear_map_as_group_element (dual_eval_map p 1) (u 0 • e p 0) ht h_eventually_pos, ?_, ?_⟩
  · change g₂.1 (h.1 (e p 0 + dual_eval_map p 1 (e p 0) • (u 0 • e p 0))) = d
    simp [basis_eval_at_index_probabilistic_independence_bounds, hh₀, hg₂]
  · change g₂.1 (h.1 (e p 1 + dual_eval_map p 1 (e p 1) • (u 0 • e p 0))) = g₂.1 u
    have hs : dual_eval_map p 1 (e p 1) = 1 := by simp [basis_eval_at_index_probabilistic_independence_bounds]
    rw [hs, one_smul, map_add, hh₁, map_smul, hh₀, sub_add_cancel]


def Z_F_family (γ : ℝ → ℝ≥0) : M.F := field B (hom (lift_to_extended_index N) γ) fun t => hom (val_power_bound N s t) γ

def one_point_from_gamma (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := jac_times_prod N (γ μ / μ.toNNReal) s

theorem field_agreement (hγ : measurable_bdd_above_on_Ico p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    parameter_constraints_modular_lift_approximations (one_point_from_gamma N s γ') (hom (lift_to_extended_index N) γ) fun t => hom (val_power_bound N s t) γ := by
  refine ⟨lipschitz_at_zero.hom_preserves_property_hom_lipschitz_continuity_properties_3 (half_deficit_satisfies_property N) hγ,
    fun t => lipschitz_at_zero.hom_preserves_property_hom_lipschitz_continuity_properties_3 (satisfies_property_lipschitz_homomorphism_fiber_function N s t) hγ, fun t μ hμ => ?_⟩
  obtain ⟨h0, ht⟩ := hom_nonzero_implies N s t hμ
  simp only [one_point_from_gamma]
  rw [← h μ h0]
  exact ht

theorem field_holds_lipschitz_homomorphism_fiber_function (hγ : measurable_bdd_above_on_Ico p γ) : parameter_constraints_modular_lift_approximations (one_point_from_gamma N s γ) (hom (lift_to_extended_index N) γ) fun t => hom (val_power_bound N s t) γ := by
  exact field_agreement N s hγ fun _ _ => rfl

theorem field_additive_decomposition (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    parameter_constraints_modular_lift_approximations (one_point_from_gamma N s (γ + γ')) (hom (lift_to_extended_index N) γ) (fun t => hom (val_power_bound N s t) γ) ∧
      parameter_constraints_modular_lift_approximations (one_point_from_gamma N s (γ + γ')) (hom (lift_to_extended_index N) γ') fun t => hom (val_power_bound N s t) γ' := by
  refine ⟨field_agreement N s hγ fun μ hμ => ?_, field_agreement N s hγ' fun μ hμ => ?_⟩
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_left hμ]
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_right hμ]

theorem field_additive_split (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    Z_F_family B N s (γ + γ') = Z_F_family B N s γ ⊞₂ Z_F_family B N s γ' := by
  obtain ⟨h1, h2⟩ := field_additive_decomposition N s hγ hγ' h0
  rw [Z_F_family, Z_F_family, Z_F_family, ← parameter_constraints_modular_lift_approximations.field_additive_field_decomposition_admissible_set_3 B h1 h2,
    lipschitz_at_zero.hom_additive_disjoint_hom_lipschitz_continuity_properties_3 (half_deficit_satisfies_property N) h0]
  congr 1
  funext t
  exact lipschitz_at_zero.hom_additive_disjoint_hom_lipschitz_continuity_properties_3
    (satisfies_property_lipschitz_homomorphism_fiber_function N s t) h0

theorem scaled_indicator_decomposition {I : Set ℝ} (hγ : measurable_bdd_above_on_Ico p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    Z_F_family B N s (ω • γ) = lift_to_extended_index N ω • V B γ ⊞₂ limit_delta_constant_weight N ω • linear_combination_of_evaluations B γ (jac_times_prod N ω s) := by
  have h_good_regime := field_agreement N s (weight_smul_preserved ω hγ) (γ' := ω • γ) fun _ _ => rfl
  have hhom : ∀ f : NNReal → NNReal, f 0 = 0 → hom f (ω • γ) = f ω • γ := fun f hf => by
    subst hI
    exact hom_indicator_lipschitz_homomorphism_fiber_function_3 f hf ω I
  have sieve_nonzero_cond : ∀ t, hom (val_power_bound N s t) (ω • γ) = val_power_bound N s t ω • γ := fun t =>
    hhom _ (satisfies_property_lipschitz_homomorphism_fiber_function N s t).zero
  rw [Z_F_family, parameter_constraints_modular_lift_approximations.field_decomposition_single_site B h_good_regime (s := jac_times_prod N ω s)
    fun u hu μ _ => ?_]
  · rw [hhom _ (half_deficit_satisfies_property N).zero, sieve_nonzero_cond,
      V_smul_scalar B hγ, eval_smul_scalar B hγ]
    simp [val_power_bound]
  · rw [sieve_nonzero_cond]
    simp [val_power_bound, Ne.symm hu]

private theorem chi_zero_equals_one (B : admissible_data_probabilistic_independence_bounds p M) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    Z_F_family B N s 0 = 0 := by
  have h := scaled_indicator_decomposition B N s zero_is_valid_exponent (Set.indicator_empty _).symm (0 : NNReal)
  rw [zero_smul, (half_deficit_satisfies_property N).zero,
    zero_lipschitz_homomorphism_fiber_function N, entropy_decomposition_determinant.normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, entropy_decomposition_determinant.normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3,
    entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right] at h
  exact h

theorem zmod_let_gamma (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (Z_F_family B N s γ) (Z_F_family B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have key : ∀ f : NNReal → NNReal, lipschitz_at_zero (N.card : NNReal) f → ∀ μ ∈ Set.Ico 1 (p : ℝ),
      |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε := fun f hf μ hμ => by
    have h1 := lipschitz_at_zero.hom_lipschitz (γ := γ) (γ' := γ') hf
      (by linarith [hμ.1] : (0 : ℝ) < μ)
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact parameter_constraints_modular_lift_approximations.field_lipschitz_estimate B (field_agreement N s hγ fun _ _ => rfl)
    (field_agreement N s hγ' fun _ _ => rfl) (by positivity)
    (key _ (half_deficit_satisfies_property N))
    fun t => key _ (satisfies_property_lipschitz_homomorphism_fiber_function N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.is_orthogonal_to_span (y v))

def commutes_with_binary_op (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  fibonacci_map_zmod_p p N (fun v => linear_combination_of_evaluations B γ v ⊞₂ y v) s = Z_F_family B N s γ ⊞₂ fibonacci_map_zmod_p p N y s

theorem predicate_holds_at_zero_lipschitz_homomorphism_fiber_function : commutes_with_binary_op B N s y 0 := by
  have hl : ∀ v, B.F 0 (one_point_to_finsupp v) = 0 := fun v =>
    B_F_zero_on_Ico B zero_is_valid_exponent (one_point_embedding_nonzero v) fun _ _ => rfl
  simp only [commutes_with_binary_op, lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations, hl, entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left, chi_zero_equals_one]

include hy

theorem commutes_with_binary_op.predicate_additive_on_disjoint_support {I : Set ℝ} (hγ : measurable_bdd_above_on_Ico p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : measurable_bdd_above_on_Ico p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : commutes_with_binary_op B N s y γ') : commutes_with_binary_op B N s y (ω • γ + γ') := by
  have h_weight_smul := weight_smul_preserved ω hγ
  have k_nonneg : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (γ μ), h0 μ, mul_zero]
  have almost_every : ∀ v ∈ N, entropy_decomposition_determinant.normed_smul_metric_space.box (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B (ω • γ + γ') v) (y v) =
      entropy_decomposition_determinant.normed_smul_metric_space.box (ω • lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v)
        (entropy_decomposition_determinant.normed_smul_metric_space.box (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ' v) (y v)) := fun v boolean_component_weight => by
    rw [linear_map_additive B h_weight_smul hγ' v, ← eval_smul_scalar B hγ ω v]
    exact entropy_decomposition_determinant.normed_smul_metric_space.special_inverse_set.shift_associativity (eval_membership_in_range B h_weight_smul v)
      (entropy_decomposition_determinant.normed_smul_metric_space.special_inverse_set.phi_from_scaled (eval_membership_in_range B hγ' v))
      (approx_set_covers (hy v boolean_component_weight) _)
  have hpos : ∀ v ∈ N, transcendence_setup_transcendence_approximation_main B γ (entropy_decomposition_determinant.normed_smul_metric_space.box (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ' v) (y v)) := fun v boolean_component_weight =>
    transcendence_setup_transcendence_approximation_main.box (nonneg_pairing_v_element hγ' hγ h0 v)
      (nonneg_pairing_of_positive hγ (hy v boolean_component_weight))
  have hX : entropy_decomposition_determinant.normed_smul_metric_space.box ((((N.card : NNReal) * ω - limit_delta_constant_weight N ω) / 2) • V B γ)
      (limit_delta_constant_weight N ω • lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ (jac_times_prod N ω s)) = Z_F_family B N s (ω • γ) :=
    (scaled_indicator_decomposition B N s hγ hI ω).symm
  have hY : fibonacci_map_zmod_p p N (fun v => entropy_decomposition_determinant.normed_smul_metric_space.box (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ' v) (y v)) s =
      entropy_decomposition_determinant.normed_smul_metric_space.box (Z_F_family B N s γ') (fibonacci_map_zmod_p p N y s) := h
  obtain ⟨h1, h2⟩ := field_additive_decomposition N s h_weight_smul hγ' k_nonneg
  unfold commutes_with_binary_op
  rw [sum_map_congruence N s almost_every, indicator_weight_aggregation_formula hγ hI ω N hpos s, hX,
    hY, field_additive_split B N s h_weight_smul hγ' k_nonneg]
  exact (entropy_decomposition_determinant.normed_smul_metric_space.special_inverse_set.shift_associativity (parameter_constraints_modular_lift_approximations.lift_zero_mem B h1)
    (entropy_decomposition_determinant.normed_smul_metric_space.special_inverse_set.phi_from_scaled (parameter_constraints_modular_lift_approximations.lift_zero_mem B h2))
    (approx_set_covers
      ((admissible_data_probabilistic_independence_bounds.orthogonal_set_is_nonempty B).fib N y s hy) _)).symm

theorem measurable_step_function_satisfies_predicate {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    measurable_bdd_above_on_Ico p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      commutes_with_binary_op B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero =>
    have h : (fun μ => if κ μ < 0 then c (κ μ) * μ.toNNReal else 0) = (0 : ℝ → NNReal) := by
      funext μ
      simp
    rw [h]
    exact ⟨zero_is_valid_exponent, predicate_holds_at_zero_lipschitz_homomorphism_fiber_function B N s⟩
  | succ n ih =>
    have h : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal +
          fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with hl | he | hg
      · simp [hl, Nat.lt_succ_of_lt hl, hl.ne]
      · simp [he]
      · simp [show ¬ κ μ < n + 1 by omega, show κ μ ≠ n by omega, show ¬ κ μ < n by omega]
    rw [h]
    have hb := measurable_level_set_is_weight (q := p) hκ n
    refine ⟨weight_add_preserved (weight_smul_preserved _ hb) ih.1,
      commutes_with_binary_op.predicate_additive_on_disjoint_support B N s hy hb rfl (c n) ih.1 (fun μ => ?_) ih.2⟩
    by_cases hμ : κ μ = n <;> simp [hμ]

omit hy [Fact p.Prime] in
theorem discrete_approximation_existence (hγ : measurable_bdd_above_on_Ico p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨fun μ => ⌊(γ μ : ℝ) / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1, ?_, fun μ hμ => ?_⟩
  · exact Nat.measurable_floor.comp
      (hγ.1.coe_nnreal_real.div (measurable_const.mul measurable_id))
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have h_delta_prime_bound : (0 : ℝ) < δ := hδ
  have preserves_independence : 0 < (δ : ℝ) * μ := mul_pos h_delta_prime_bound hμ0
  have hx0 : 0 ≤ (γ μ : ℝ) / (δ * μ) := div_nonneg (NNReal.coe_nonneg _) preserves_independence.le
  have gamma_vanishing : (γ μ : ℝ) ≤ C := NNReal.coe_le_coe.mpr (hC ⟨μ, hμ, rfl⟩)
  have valuation_compat_2 : (0 : ℝ) ≤ C := C.2
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_⟩
  · rw [div_le_div_iff₀ preserves_independence h_delta_prime_bound]
    have h1 : (γ μ : ℝ) * δ ≤ C * δ := mul_le_mul_of_nonneg_right gamma_vanishing h_delta_prime_bound.le
    have h2 : (C : ℝ) * δ ≤ C * (δ * μ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h_delta_prime_bound.le hμ.1) valuation_compat_2
    linarith
  · have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ))
    rw [le_div_iff₀ preserves_independence] at h1
    rw [div_lt_iff₀ preserves_independence] at h2
    rw [abs_of_nonneg (by linarith)]
    nlinarith [hμ.2]

theorem predicate_holds_for_all_valid_gamma (hγ : measurable_bdd_above_on_Ico p γ) : commutes_with_binary_op B N s y γ := by
  set R := √(B.m.real Set.univ)
  set k : ℝ := (Fintype.card (OnePoint (ZMod p)) : ℝ)
  set K : ℝ := (p : ℝ) * (N.card * R) + (2 + k) * (N.card * p * R) with h_k_def_2
  have hK : 0 ≤ K := by positivity
  have key : ∀ δ : NNReal, 0 < δ →
      dist (fibonacci_map_zmod_p p N (fun v => entropy_decomposition_determinant.normed_smul_metric_space.box (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v) (y v)) s)
        (entropy_decomposition_determinant.normed_smul_metric_space.box (Z_F_family B N s γ) (fibonacci_map_zmod_p p N y s)) ≤ δ * K := by
    intro δ hδ
    obtain ⟨κ, n, hκ, hk⟩ := discrete_approximation_existence hγ hδ
    set γ' : ℝ → NNReal := fun μ => if κ μ < n then (κ μ : NNReal) * δ * μ.toNNReal else 0
      with h_gamma_def_2
    have h_valuation_prop_2 : measurable_bdd_above_on_Ico p γ' ∧ commutes_with_binary_op B N s y γ' :=
      measurable_step_function_satisfies_predicate B N s hy hκ (fun j => (j : NNReal) * δ) n
    obtain ⟨hγ', hf'⟩ := h_valuation_prop_2
    have hd : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      obtain ⟨hlt, hb⟩ := hk μ hμ
      simp only [h_gamma_def_2, hlt, ↓reduceIte, NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ (by linarith [hμ.1] : (0 : ℝ) ≤ μ)]
      exact hb
    have hε : (0 : ℝ) ≤ δ * p := by positivity
    have hL : dist (fibonacci_map_zmod_p p N (fun v => entropy_decomposition_determinant.normed_smul_metric_space.box (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v) (y v)) s)
        (fibonacci_map_zmod_p p N (fun v => entropy_decomposition_determinant.normed_smul_metric_space.box (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ' v) (y v)) s) ≤
          N.card * (δ * p * R) := by
      refine (sum_map_lipschitz N _ _ s).trans ?_
      calc ∑ v ∈ N, dist (entropy_decomposition_determinant.normed_smul_metric_space.box (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v) (y v))
            (entropy_decomposition_determinant.normed_smul_metric_space.box (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ' v) (y v))
          ≤ ∑ _v ∈ N, δ * p * R := Finset.sum_le_sum fun v _ => by
            refine (entropy_decomposition_determinant.normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
            rw [dist_self, add_zero]
            exact distance_upper_bound_orthogonal_lift_decomposition B hγ hγ' (one_point_embedding_nonzero v) hε hd
        _ = N.card * (δ * p * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    have option_equiv_eq : dist (entropy_decomposition_determinant.normed_smul_metric_space.box (Z_F_family B N s γ') (fibonacci_map_zmod_p p N y s))
        (entropy_decomposition_determinant.normed_smul_metric_space.box (Z_F_family B N s γ) (fibonacci_map_zmod_p p N y s)) ≤ (2 + k) * (N.card * (δ * p) * R) := by
      refine (entropy_decomposition_determinant.normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
      rw [dist_self, add_zero, dist_comm]
      exact zmod_let_gamma B N s hγ hγ' hε hd
    have hf'' : fibonacci_map_zmod_p p N (fun v => entropy_decomposition_determinant.normed_smul_metric_space.box (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ' v) (y v)) s =
        entropy_decomposition_determinant.normed_smul_metric_space.box (Z_F_family B N s γ') (fibonacci_map_zmod_p p N y s) := hf'
    calc _ ≤ _ := dist_triangle _ (entropy_decomposition_determinant.normed_smul_metric_space.box (Z_F_family B N s γ') (fibonacci_map_zmod_p p N y s)) _
      _ ≤ N.card * (δ * p * R) + (2 + k) * (N.card * (δ * p) * R) :=
          add_le_add (by rw [← hf'']; exact hL) option_equiv_eq
      _ = δ * K := by rw [h_k_def_2]; ring
  unfold commutes_with_binary_op
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  have hδ : 0 < (ε / (K + 1)).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  refine (key _ hδ).trans ?_
  rw [Real.coe_toNNReal _ (by positivity), zero_add, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith

omit hy in
theorem operator_equals_alternative_formulation (hγ : measurable_bdd_above_on_Ico p γ) : fibonacci_map_zmod_p p N (linear_combination_of_evaluations B γ) s = Z_F_family B N s γ := by
  have h := predicate_holds_for_all_valid_gamma B N s (y := fun _ => 0)
    (fun _ _ => (admissible_data_probabilistic_independence_bounds.orthogonal_set_is_nonempty B).cone.zero) hγ
  have h0 : fibonacci_map_zmod_p p N (fun _ => (0 : M.F)) s = 0 := P_at_zero_equals_zero p _ _
  unfold commutes_with_binary_op at h
  simpa only [entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right, h0] using h

omit hy in
theorem exists_valid_set_orthogonality {d d' : finsupp_zmod_p p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : admissible_data_probabilistic_independence_bounds p M, B'.m = B.m ∧
    (∀ y, B.is_orthogonal_to_span y → B'.is_orthogonal_to_span y) ∧ ∀ γ, measurable_bdd_above_on_Ico p γ → ∀ v, B.F γ (one_point_linear_evaluation p d d' v) = linear_combination_of_evaluations B' γ v := by
  obtain ⟨g, hg0, hg1⟩ := exists_map_two_independent_vectors hd
  refine ⟨compose_structure_with_map B g, rfl, fun y hy d₁ φ hφ h_phi_4 => ?_, fun γ _ v => ?_⟩
  · have hd₁ : d₁ ≠ 0 := fun h => h_phi_4 (by rw [h, map_zero])
    rw [transformed_F_eval_on_linear_equiv B g 1 hd₁, transformed_H_eval_on_linear_equiv B g 1 hφ]
    exact hy _ _ (compose_with_equiv_symm_preserves_property g hφ) (by simpa using h_phi_4)
  · change B.F γ (one_point_linear_evaluation p d d' v) = (compose_structure_with_map B g).F γ (one_point_to_finsupp v)
    rw [transformed_F_eval_on_linear_equiv B g γ (one_point_embedding_nonzero v)]
    congr 1
    rcases v with _ | t
    · simp [one_point_to_finsupp, one_point_linear_evaluation, hg1]
    · simp [one_point_to_finsupp, one_point_linear_evaluation, hg0, hg1]

end entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
